import OneMax.Local.Detect
import OneMax.Local.Converse

noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical

variable {n m t N : ℕ}

/-- The walk starts at zero, visits each mask on a round trip, then generates the
decoded string. -/
structure Static (n : ℕ) where
  I : Type
  [fin : Fintype I]
  query : I → Bits n
  decode : ℤ → (I → ℤ) → Bits n

attribute [local instance] Static.fin

namespace Static
variable (T : Static n)
def output (x : Bits n) := T.decode (score (zeroBits n) x) (fun i => score (T.query i) x)
def successes := univ.filter (fun z : Bits n => T.output z = z)
def count := Fintype.card T.I + 1
def moves := 2*(∑ i, dist (T.query i) (zeroBits n)) + n

lemma movement (x : Bits n) : dist x (zeroBits n) ≤ n := by
  unfold dist
  exact (sum_le_card_nsmul _ _ 1 (by intro i _; split <;> decide)).trans_eq (by simp)

lemma walk (x : Bits n) : ∃ k ≤ T.moves, ∃ S, Walk false (zeroBits n) k S ∧
    T.output x ∈ S ∧ ∀ i, T.query i ∈ S := by
  suffices aux : ∀ U : Finset T.I, ∃ k ≤ 2*(∑ i ∈ U, dist (T.query i) (zeroBits n)) + n,
      ∃ S, Walk false (zeroBits n) k S ∧ T.output x ∈ S ∧ ∀ i ∈ U, T.query i ∈ S by
    simpa [moves] using aux univ
  intro U
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨S,hs,h⟩ := (Walk.done (reject := false) (T.output x)).prepend (zeroBits n)
    exact ⟨_, by simpa [symm_dist (zeroBits n)] using movement (T.output x), S,h,
      hs (mem_singleton_self _), by simp⟩
  | @insert i U hi ih =>
    obtain ⟨k,hk,S,hs,ho,hu⟩ := ih
    obtain ⟨A,hA,wa⟩ := hs.prepend (T.query i)
    obtain ⟨B,hB,wb⟩ := wa.prepend (zeroBits n)
    refine ⟨_,?_,B,wb,hB (hA ho),?_⟩
    · rw [sum_insert hi, symm_dist (zeroBits n)]; omega
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j; exact hB wa.mem
    exact hB (hA (hu j h))

end Static

lemma pad_count {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (x : A → Bool) :
    (∑ i, if pad e x i then 1 else 0 : ℕ) = ∑ i, if x i then 1 else 0 := by
  rw [← sum_subset (subset_univ (univ.image e)) (f := fun i => if pad e x i then (1:ℕ) else 0)
    (by intro i _ hi; simp only [mem_image, mem_univ, true_and] at hi
        simp [pad, Function.extend_apply' _ _ _ hi]),
    sum_image e.injective.injOn]
  simp [pad,e.injective.extend_apply]

theorem static_plan (hm : m ≤ n) (cover : m ≤ N*(t*2^(t-1))) :
    ∃ T : Static n, T.count ≤ N*2^t + 1 ∧ T.moves ≤ 2*(m*2^t) + n ∧
      2^m ≤ T.successes.card := by
  obtain ⟨A,B,ia,ib,M,hA,hB,hM⟩ := blocks t
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin N × A)
    (by simpa [hA] using cover)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin n)
    (by simpa using hm)
  let R i := tile N M i ∘ f
  let X i := pad e (R i)
  let ans (z : Bits m) := (score (zeroBits n) (pad e z), fun i => score (X i) (pad e z))
  have inj : Function.Injective ans := by
    intro z y h
    have h0 : score (zeroBits n) (pad e z) = score (zeroBits n) (pad e y) := congrArg Prod.fst h
    apply pad_inj f
    apply tile_detect N M hM
    intro i
    have hi : score (X i) (pad e z) = score (X i) (pad e y) :=
      congrFun (congrArg Prod.snd h) i
    rw [scored (X i) (pad e z), scored (X i) (pad e y), h0] at hi
    have eq (x) : overlap (X i) (pad e x) = readMask (tile N M i) (pad f x) := by
      change readMask (X i) (pad e x) = _
      rw [padded, padded]
      have he : X i ∘ e = R i := funext fun j => e.injective.extend_apply (R i) (fun _ => false) j
      rw [he]
    rw [eq z, eq y] at hi
    omega
  let T : Static n := { I := Fin N × B, query := X, decode :=
    fun s v => Function.extend ans (pad e) (fun _ => zeroBits n) (s,v) }
  refine ⟨T,?_,?_,?_⟩
  · simp only [Static.count, T, Fintype.card_prod, Fintype.card_fin]
    gcongr; omega
  · have he (i) : dist (X i) (zeroBits n) = ∑ j, if R i j then 1 else 0 := by
      rw [← pad_count e]
      apply sum_congr rfl
      intro j _
      cases h : pad e (R i) j <;> simp [X,h,zeroBits]
    change 2*(∑ i, dist (X i) (zeroBits n)) + n ≤ _
    simp_rw [he]
    rw [sum_comm]
    have hle (j) : (∑ i, if R i j then 1 else 0 : ℕ) ≤ 2^t :=
      (tile_weight N M (f j)).trans (by omega)
    have hh := sum_le_sum (s := univ) (fun j _ => hle j)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hh
    omega
  have sub : univ.image (pad e) ⊆ T.successes := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact inj.extend_apply (pad e) (fun _ => zeroBits n) z
  simpa [card_image_of_injective _ (pad_inj e), bits_card] using card_le_card sub

end OneMax.Local
