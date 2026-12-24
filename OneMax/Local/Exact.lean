import OneMax.Local.Payoffs

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

/-- Encode a bit string by its set of ones. Sites are zero based. -/
abbrev Pt := Finset ℕ
def marks (n : ℕ) (p z : Pt) : ℤ := n - (p.card:ℤ) - z.card + 2*(p ∩ z).card

def toggle (p : Pt) (i : ℕ) : Pt := if i ∈ p then p.erase i else insert i p

abbrev Tape (n B : ℕ) := Fin B → Fin n
def site (v : Tape n B) (i : ℕ) := if h : i < B then (v ⟨i,h⟩).val else n
def seenAt (v : Tape n B) (i : ℕ) := (range i).image (site v)
lemma seen_step (v : Tape n B) (i : ℕ) :
    seenAt v (i+1) = insert (site v i) (seenAt v i) := by
  simp [seenAt,range_add_one]

lemma more (v : Tape n B) (h : i ≤ j) : seenAt v i ⊆ seenAt v j :=
  image_mono _ (range_mono h)

lemma domain (v : Tape n B) (h : i ≤ B) : seenAt v i ⊆ range n := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have l := (mem_range.mp ha).trans_le h
  simp [site,l]

/-- The converse fixes a complete site tape and records each target's trajectory and
scored points. Padding extends stopped runs to the horizon. -/
structure Path (n B : ℕ) where
  state : Tape n B → Pt → ℕ → Pt
  paid : Tape n B → Pt → Finset Pt
  out : Tape n B → Pt → Pt

namespace Path
variable (A : Path n B)
def child (v : Tape n B) (z : Pt) (i : ℕ) := toggle (A.state v z i) (site v i)
def made (v : Tape n B) (z : Pt) (i : ℕ) (p : Pt) :=
  p = ∅ ∨ ∃ k < i, p = A.child v z k
def won (hit : Bool) (v : Tape n B) (z : Pt) :=
  if hit then A.made v z B z else A.out v z = z
def changes (v : Tape n B) (z : Pt) :=
  (range B).filter fun i => A.state v z (i+1) ≠ A.state v z i
def losses (v : Tape n B) (z : Pt) :=
  (range B).filter fun i => marks n (A.state v z (i+1)) z < marks n (A.state v z i) z
def same (v : Tape n B) (z y : Pt) (i : ℕ) :=
  ∀ p ∈ A.paid v z, A.made v z i p → marks n p z = marks n p y

/-- Separating two decisions requires a distinguishing score at an available point.
The relaxation credits later payments at such points and constrains hit paths through
their first hit. -/
structure Legal (hit : Bool) (P w q : ℕ) : Prop where
  initial : ∀ v z, A.state v z 0 = ∅
  moves : ∀ v z i, i < B → A.state v z (i+1) = A.state v z i ∨
    A.state v z (i+1) = A.child v z i
  budget : ∀ v z, (A.paid v z).card ≤ q
  parents : ∀ v z, (A.changes v z).card ≤ P
  worsening : ∀ v z, (A.losses v z).card ≤ w
  returns : ∀ v z, A.made v z B (A.out v z)
  scores : ∀ v z p, p ∈ A.paid v z → A.made v z B p
  decision : ∀ v z y i, i < B → z ⊆ range n → y ⊆ range n →
    ¬ A.made v z (i+1) z → ¬ A.made v y (i+1) y →
    A.same v z y (i+1) → A.state v z (i+1) = A.state v y (i+1)
  report : hit = false → ∀ v z y, z ⊆ range n → y ⊆ range n →
    A.same v z y B → A.out v z = A.out v y

variable {A} {P w : ℕ}
lemma Legal.sub (h : A.Legal hit P w q) (v : Tape n B) (z : Pt) (hi : i ≤ B) :
    A.state v z i ⊆ seenAt v i := by
  induction i with
  | zero => simp [h.initial]
  | succ i ih =>
    rw [seen_step]
    rcases h.moves v z i hi with hh|hh
    · rw [hh]; exact (ih (by omega)).trans (subset_insert ..)
    rw [hh,child,toggle]
    split
    · exact (erase_subset ..).trans ((ih (by omega)).trans (subset_insert ..))
    exact insert_subset_insert _ (ih (by omega))

lemma Legal.reachable (h : A.Legal hit P w q) {v : Tape n B} {z p : Pt}
    (hi : i ≤ B) (hp : A.made v z i p) : p ⊆ seenAt v i := by
  rcases hp with rfl|⟨j,hj,rfl⟩
  · simp
  apply Subset.trans _ (more v hj)
  rw [seen_step,child,toggle]
  split
  · exact (erase_subset ..).trans ((h.sub v z (by omega)).trans (subset_insert ..))
  exact insert_subset_insert _ (h.sub v z (by omega))

lemma Legal.success (h : A.Legal hit P w q) {v : Tape n B} {z : Pt}
    (hz : A.won hit v z) : A.made v z B z := by
  unfold won at hz
  split at hz
  · exact hz
  simpa only [hz] using h.returns v z

def complete (A : Path n B) (hit : Bool) : Prop := ∀ v z, z ⊆ seenAt v B → A.won hit v z

end Path
end OneMax.Local.Zero
