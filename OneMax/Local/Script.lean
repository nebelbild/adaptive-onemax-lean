import OneMax.Local.Game
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n q k : ℕ} {B : Caps} {S : Finset (Bits n)}

lemma self (x : Bits n) : dist x x = 0 := same_dist.mpr rfl

/-- Time of a visit along an accepted walk. -/
lemma stamped {x : Bits n} {W : Finset (Bits n)} (h : Walk false x k W) :
    ∃ t : Bits n → ℕ, (∀ i ∈ W, t i ≤ k ∧ dist i x ≤ t i) ∧
    ∀ i ∈ W, ∀ j ∈ W, t i ≤ t j → dist j i ≤ t j - t i := by
  induction h with
  | done x => exact ⟨fun _ => 0,by simp [self]⟩
  | @step x y p l T h move w ih =>
    have he : p = y := by simpa using move
    subst p
    obtain ⟨t,h₁,h₂⟩ := ih
    have hi : insert y T = T := insert_eq_of_mem w.mem
    rw [hi]
    let a (i : Bits n) := if i = x then 0 else t i+1
    have hh (i) (h' : i ∈ insert x T) : a i ≤ l+1 ∧ dist i x ≤ a i := by
      by_cases hx : i = x
      · subst i; simp [a,self]
      obtain ⟨hc,hd⟩ := h₁ i ((mem_insert.mp h').resolve_left hx)
      rw [show a i = t i+1 by simp [a,hx]]
      exact ⟨by omega,(triangle i y x).trans
        (Nat.add_le_add hd (by rw [symm_dist,h]))⟩
    refine ⟨a,hh,?_⟩
    intro i hi j hj hle
    by_cases hx : i = x
    · subst i; simpa [a] using (hh j hj).2
    by_cases hy : j = x
    · simp [a,hx,hy] at hle
    simp only [a,if_neg hx,if_neg hy] at hle ⊢
    have := h₂ i ((mem_insert.mp hi).resolve_left hx) j ((mem_insert.mp hj).resolve_left hy)
      (by omega)
    omega

def fromWalk {X : Fin q → Bits n} {M : ℕ}
    (h : ∃ k ≤ M, ∃ W, Walk false (zeroBits n) k W ∧ ∀ i, X i ∈ W) :
    Archive X 1 M := by
  choose t ht using (fun w : {p : ℕ × Finset (Bits n) //
    p.1 ≤ M ∧ Walk false (zeroBits n) p.1 p.2 ∧ ∀ i, X i ∈ p.2} => stamped w.property.2.1)
  let w : {p : ℕ × Finset (Bits n) //
      p.1 ≤ M ∧ Walk false (zeroBits n) p.1 p.2 ∧ ∀ i, X i ∈ p.2} :=
    ⟨(h.choose,h.choose_spec.2.choose),h.choose_spec.1,h.choose_spec.2.choose_spec⟩
  have mem := w.property.2.2
  exact ⟨fun i => t w (X i),X,
    fun i => ((ht w).1 _ (mem i)).1.trans w.property.1,
    fun i => ((ht w).1 _ (mem i)).2,
    fun i j => (ht w).2 _ (mem i) _ (mem j),fun i => by rw [self]; decide⟩

structure Script (S : Finset (Bits n)) (q : ℕ) where
  rows : S → Fin q → Bits n
  prior : ∀ x y i, Prior (fun t j => score (rows t j) t.val) x y i → rows x i = rows y i

namespace Script
variable (A : Script S q)

def data (x : S) (j : Fin q) := score (A.rows x j) x.val

def fixed (X : Fin q → Bits n) : Script S q :=
  ⟨fun _ => X,fun _ _ _ _ => rfl⟩

def add (Y : S → Fin k → Bits n) (ok : ∀ x y, A.data x = A.data y → Y x = Y y) :
    Script S (q+k) where
  rows x := Fin.append (A.rows x) (Y x)
  prior x y i h := by
    refine Fin.addCases (m := q) (n := k) (motive := fun i =>
      Prior (fun t j => score (Fin.append (A.rows t) (Y t) j) t.val) x y i →
        Fin.append (A.rows x) (Y x) i = Fin.append (A.rows y) (Y y) i) ?_ ?_ i h
    · intro a ha
      simp only [Fin.append_left]
      apply A.prior
      intro j hj
      have ht := ha (Fin.castAdd k j) (by simpa)
      simpa only [Fin.append_left] using ht
    intro a ha
    simp only [Fin.append_right]
    apply congrFun
    apply ok
    funext j
    have ht := ha (Fin.castAdd k j) (by change j.val < q+a.val; omega)
    simpa only [data,Fin.append_left] using ht

lemma split {Y : S → Fin k → Bits n} {ok} {x y : S}
    (h : (A.add Y ok).data x = (A.add Y ok).data y) :
    A.data x = A.data y ∧ (∀ i, score (Y x i) x.val = score (Y y i) y.val) := by
  constructor
  · funext j
    simpa only [data,add,Fin.append_left] using congrFun h (Fin.castAdd k j)
  intro j
  simpa only [data,add,Fin.append_right] using congrFun h (Fin.natAdd q j)

lemma mem {Y : S → Fin k → Bits n} {ok} {x : S} {W : Finset (Bits n)}
    (h : ∀ i, A.rows x i ∈ W) (h' : ∀ i, Y x i ∈ W) :
    ∀ i, (A.add Y ok).rows x i ∈ W := by
  intro i
  refine Fin.addCases (m := q) (n := k) ?_ ?_ i
  · simpa only [add,Fin.append_left] using h
  simpa only [add,Fin.append_right] using h'


theorem records (B : Caps) (inj : Function.Injective A.data)
    (walk : ∀ x, ∃ l ≤ B.M n, ∃ W, Walk false (zeroBits n) l W ∧ ∀ i, A.rows x i ∈ W) :
    Nonempty (Replay S q 1 (B.M n) (B.H n)) := by
  have hH := B.H_pos n
  refine ⟨⟨fun _ => ⟨0,hH⟩,A.rows,fun x => fromWalk (walk x),fun x y _ => A.prior x y,
    fun _ => Function.extend A.data Subtype.val (fun _ => zeroBits n),?_⟩⟩
  intro x
  exact inj.extend_apply (Subtype.val : S → Bits n) (fun _ => zeroBits n) x

end Script

lemma pad_replay {M H : ℕ} (h : Nonempty (Replay S q 1 M H)) (hk : q ≤ k) :
    Nonempty (Replay S k 1 M H) := by
  obtain ⟨A⟩ := h
  let f (x : S) (i : Fin k) := if hi : i.val < q then A.paid x ⟨i,hi⟩ else zeroBits n
  let a (x : S) := A.saved x
  let g (x : S) (i : Fin k) := if hi : i.val < q then (a x).birth ⟨i,hi⟩ else 0
  let p (x : S) (i : Fin k) := if hi : i.val < q then (a x).parent ⟨i,hi⟩ else zeroBits n
  have ar (x : S) : Nonempty (Archive (f x) 1 M) := by
    refine ⟨⟨g x,p x,?_,?_,?_,?_⟩⟩
    · intro i; unfold g; split; exact (a x).cap _; omega
    · intro i; unfold g p; split; exact (a x).start _; simp [self]
    · intro i j; unfold g p
      split_ifs with hj hi
      · exact (a x).path _ _
      · intro hle
        rw [symm_dist]
        have := (a x).start ⟨i,hj⟩
        omega
      · intro; simpa using (a x).start ⟨j,by assumption⟩
      · simp [self]
    · intro i; unfold f p; split; exact (a x).out _; simp [self]
  refine ⟨⟨A.label,f,fun x => Classical.choice (ar x),?_,
    fun l d => A.answer l (fun i => d (Fin.castLE hk i)),?_⟩⟩
  · intro x y h i hi
    unfold f
    split
    · apply A.next _ _ h
      intro j hj
      have e := hi (Fin.castLE hk j) hj
      simpa [f] using e
    rfl
  intro x
  simpa [f] using A.correct x

end OneMax.Local
