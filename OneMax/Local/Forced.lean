import OneMax.Local.Exact

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

variable {A : Path n B} {P w : ℕ} {v : Tape n B}

def ordered (v : Tape n B) := ∀ i < B, site v i = min i (n-1)

lemma ordered_exists (hn : 0 < n) (B : ℕ) : ∃ v : Tape n B, ordered v := by
  refine ⟨fun i => ⟨min i.val (n-1),by omega⟩,fun i hi => ?_⟩
  simp [site,hi]

lemma covers_all (hv : ordered v) (hb : n ≤ B) : seenAt v B = range n := by
  apply Subset.antisymm (domain v le_rfl)
  intro i hi
  have hi' := mem_range.mp hi
  exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by rw [hv i (by omega)]; omega⟩

lemma later (hv : ordered v) (hi : i < n-1) (hj : j < B) (h : j ≠ i) :
    site v j ≠ i := by rw [hv j hj]; omega

lemma unseen_last (hv : ordered v) (hi : i ≤ n-1) (hb : n ≤ B) :
    n-1 ∉ seenAt v i := by
  intro hm
  obtain ⟨l,hl,he⟩ := mem_image.mp hm
  have := mem_range.mp hl
  rw [hv l (by omega)] at he
  omega

lemma no_early (L : A.Legal hit P w q) (hv : ordered v) (hi : i ≤ n-1)
    (hb : n ≤ B) {z : Pt} (hz : n-1 ∈ z) : ¬ A.made v z i z :=
  fun hm => unseen_last hv hi hb (L.reachable (by omega) hm hz)

lemma bit_eq {x : Pt} (hne : j ≠ i) : i ∈ toggle x j ↔ i ∈ x := by
  unfold toggle
  split <;> simp [Ne.symm hne]

/-- A site visited once before the last must be decided correctly then. -/
lemma forced (L : A.Legal hit P w q) (C : A.complete hit) (hv : ordered v)
    (hb : n ≤ B) (hi : i < n-1) {z : Pt} (hz : z ⊆ range n) (hl : n-1 ∈ z) :
    i ∈ A.state v z (i+1) ↔ i ∈ z := by
  have stable (k) (a : i < k) (b : k ≤ B) :
      i ∈ A.state v z k ↔ i ∈ A.state v z (i+1) := by
    induction k, a using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rcases L.moves v z k b with e|e
      · rw [e]; exact ih (by omega)
      rw [e,Path.child,bit_eq (later hv hi b (by omega))]
      exact ih (by omega)
  have hm := L.success (C v z (by rw [covers_all hv hb]; exact hz))
  rcases hm with e|⟨k,hk,e⟩
  · simp [e] at hl
  have hki : i < k := by
    by_contra! h
    exact no_early L hv (show k+1 ≤ n-1 by omega) hb hl (Or.inr ⟨k,by omega,e⟩)
  have ht : i ∈ z ↔ i ∈ A.child v z k := by conv_lhs => rw [e]
  exact ((ht.trans (bit_eq (later hv hi hk (by omega)))).trans (stable k hki hk.le)).symm

def hard (n : ℕ) : Pt := {n-3,n-1}

lemma two_in (h : 4 ≤ n) : hard n ⊆ range n := by
  intro a ha
  simp [hard] at ha
  rw [mem_range]; omega

lemma idle (hn : 4 ≤ n) (L : A.Legal hit P w q) (C : A.complete hit) (hv : ordered v)
    (hb : n ≤ B) (hi : i ≤ n-3) : A.state v (hard n) i = ∅ := by
  induction i with
  | zero => exact L.initial _ _
  | succ i ih =>
    have h := forced L C hv hb (show i < n-1 by omega) (two_in hn) (by simp [hard])
    have he := ih (by omega)
    rcases L.moves v (hard n) i (by omega) with e|e
    · exact e.trans he
    rw [e,Path.child,he,hv i (by omega),min_eq_left (by omega)] at h
    simp [toggle,hard,show i ≠ n-3 by omega,show i ≠ n-1 by omega] at h

lemma points (hn : 4 ≤ n) (L : A.Legal hit P w q) (C : A.complete hit) (hv : ordered v)
    (hb : n ≤ B) (hi : i ≤ n-3) {p : Pt} (h : A.made v (hard n) (i+1) p) :
    p = ∅ ∨ ∃ t ≤ i, p = {t} := by
  rcases h with e|⟨t,ht,rfl⟩
  · exact .inl e
  refine .inr ⟨t,by omega,?_⟩
  rw [Path.child,idle hn L C hv hb (by omega),hv t (by omega),min_eq_left (by omega)]
  simp [toggle]

end OneMax.Local.Zero
