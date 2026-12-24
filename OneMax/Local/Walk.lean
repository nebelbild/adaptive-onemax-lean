import OneMax.Local.Birth

/-! Tours on the Boolean cube. -/
namespace OneMax.Local

open Finset
variable {n : ℕ}

lemma same_dist {x y : Bits n} : dist x y = 0 ↔ x = y := by
  simp [dist, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), funext_iff]

theorem closer {x y : Bits n} (h : dist x y ≠ 0) :
    ∃ z, dist x z = 1 ∧ dist z y + 1 = dist x y := by
  have ne : x ≠ y := mt same_dist.mpr h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let z := Function.update x i (y i)
  have hz (j) (hj : j ≠ i) : z j = x j := Function.update_of_ne hj _ _
  have eq : z i = y i := Function.update_self ..
  refine ⟨z, ?_, ?_⟩
  · unfold dist
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [eq, hi]
    · intro j _ hj; simp [hz j hj]
  unfold dist
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => if x j = y j then 0 else 1)
    (mem_univ i)]
  have rest : ∑ j ∈ univ.erase i, (if z j = y j then 0 else 1 : ℕ) =
      ∑ j ∈ univ.erase i, (if x j = y j then 0 else 1 : ℕ) :=
    sum_congr rfl fun j hj => by rw [hz j (mem_erase.mp hj).1]
  simp [rest, eq, hi, add_comm]

/-- The origin of a walk and all children count as visits. -/
inductive Walk (reject : Bool) : Bits n → ℕ → Finset (Bits n) → Prop
  | done (x) : Walk reject x 0 {x}
  | step {x y p l S} (flip : dist x y = 1)
      (move : p = y ∨ reject = true ∧ p = x) (tail : Walk reject p l S) :
      Walk reject x (l+1) (insert x (insert y S))

variable {b : Bool} {x y : Bits n} {S : Finset (Bits n)} {l : ℕ}

lemma Walk.mem (h : Walk b x l S) : x ∈ S := by cases h <;> simp

lemma Walk.prepend (h : Walk b y l S) (x : Bits n) :
    ∃ T, S ⊆ T ∧ Walk b x (dist x y + l) T := by
  suffices aux : ∀ k x, dist x y = k → ∃ T, S ⊆ T ∧ Walk b x (k+l) T from aux _ x rfl
  intro k
  induction k with
  | zero =>
    intro a ha
    rw [same_dist.mp ha, zero_add]
    exact ⟨S, Subset.rfl, h⟩
  | succ k ih =>
    intro a ha
    obtain ⟨z,hz,hk⟩ := closer (x := a) (y := y) (by omega)
    obtain ⟨T,hT,ht⟩ := ih z (by omega)
    rw [Nat.succ_add]
    exact ⟨_, hT.trans ((subset_insert ..).trans (subset_insert ..)), .step hz (.inl rfl) ht⟩

end OneMax.Local
