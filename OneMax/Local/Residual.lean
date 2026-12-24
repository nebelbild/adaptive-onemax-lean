import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

noncomputable section
namespace OneMax.Local
open Finset Submodule
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [LinearOrder ι]

def past (X : ι → E) (i : ι) := span ℝ (X '' Set.Iio i)
def res (X : ι → E) (i : ι) : E := X i - (past X i).starProjection (X i)

lemma pmem (X : ι → E) (i : ι) : (past X i).starProjection (X i) ∈ past X i :=
  ((past X i).orthogonalProjection (X i)).property

lemma perpendicular (X : ι → E) (i : ι) {v : E} (h : v ∈ past X i) :
    ⟪v, res X i⟫ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (sub_starProjection_mem_orthogonal (X i)) v h

lemma res_diag (X : ι → E) (i : ι) : ⟪X i, res X i⟫ = ‖res X i‖^2 := by
  calc
    _ = ⟪res X i, res X i⟫ := by
      conv_rhs => lhs; unfold res
      rw [inner_sub_left, perpendicular _ _ (pmem _ _), sub_zero]
    _ = _ := real_inner_self_eq_norm_sq _

lemma res_le (X : ι → E) (i : ι) : ‖res X i‖^2 ≤ ‖X i‖^2 := by
  have h := norm_sub_sq_real (X i) (res X i)
  rw [res_diag] at h
  nlinarith [sq_nonneg ‖X i - res X i‖]

omit [FiniteDimensional ℝ E] in
lemma early (X : ι → E) {i j : ι} (h : i < j) : X i ∈ past X j :=
  subset_span ⟨i, h, rfl⟩

lemma res_orth (X : ι → E) {i j : ι} (h : i ≠ j) :
    ⟪res X i, res X j⟫ = 0 := by
  have aux (a b : ι) (hab : a < b) : ⟪res X a, res X b⟫ = 0 := by
    apply perpendicular
    have hs : past X a ≤ past X b := span_mono (Set.image_mono (Set.Iio_subset_Iio hab.le))
    exact (past X b).sub_mem (early X hab) (hs (pmem X a))
  rcases lt_or_gt_of_ne h with h|h
  · exact aux _ _ h
  rw [real_inner_comm]; exact aux _ _ h

omit [FiniteDimensional ℝ E] [LinearOrder ι] in
lemma weighted_bessel [Fintype ι] (r : ι → E) (D : ι → ℝ)
    (orth : ∀ i j, i ≠ j → ⟪r i, r j⟫ = 0)
    (hd : ∀ i, 0 < D i) (hs : ∀ i, ‖r i‖^2 ≤ D i) (z : E) :
    (∑ i, ⟪r i, z⟫^2 / D i) ≤ ‖z‖^2 := by
  let c := fun i => ⟪r i,z⟫ / D i
  let y := ∑ i, c i • r i
  have hy (i) : ⟪r i,y⟫ = c i * ‖r i‖^2 := by
    unfold y
    rw [inner_sum, sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    · intro j _ h; rw [real_inner_smul_right, orth i j h.symm, mul_zero]
    · simp
  have he : ⟪y,z⟫ = ∑ i, ⟪r i,z⟫^2 / D i := by
    rw [show y = ∑ i, c i • r i from rfl, sum_inner]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left]; dsimp [c]; ring
  have hle : ‖y‖^2 ≤ ⟪y,z⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold y
    rw [sum_inner, he]
    refine sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left, hy, ← mul_assoc, ← sq]
    apply (mul_le_mul_of_nonneg_left (hs i) (sq_nonneg (c i))).trans
    exact le_of_eq (by dsimp [c]; have := hd i; field_simp)
  rw [← he]
  nlinarith [norm_sub_sq_real y z, sq_nonneg ‖y-z‖]

end OneMax.Local
