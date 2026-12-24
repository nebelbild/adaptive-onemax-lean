import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A unit-cell bound and a Kraft inequality for adaptive integer answers. -/
noncomputable section
namespace OneMax.Local
open Finset Real MeasureTheory

private lemma cell (t b : ℝ) :
    exp (-b * (t^2 + 1/12)) ≤
      ∫ x in Set.Ioc (t-1/2) (t+1/2), exp (-b * x^2) := by
  let m := -b * (t^2 + 1/12)
  have hl : t - 1/2 ≤ t + 1/2 := by linarith
  rw [← intervalIntegral.integral_of_le hl]
  calc
    _ = ∫ x in (t-1/2)..(t+1/2), exp m * (-b * x^2 + (1-m)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
        smul_eq_mul]
      dsimp [m]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hl
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x _
      rw [mul_comm, ← le_div_iff₀ (exp_pos m), ← Real.exp_sub]
      convert Real.add_one_le_exp (-b*x^2-m) using 1
      ring

def mass (s D p : ℝ) (a : ℤ) :=
  exp (-((1:ℝ) / (2*s*D)) * (((a:ℝ)-p)^2 + 1/12)) / √(2*π*s*D)

theorem mass_sum (s D p : ℝ) (hs : 0 < s) (hd : 0 < D) (t : Finset ℤ) :
    (∑ a ∈ t, mass s D p a) ≤ 1 := by
  let b := 1/(2*s*D)
  let I := fun a : ℤ => Set.Ioc ((a:ℝ)-p-1/2) ((a:ℝ)-p+1/2)
  have hi := integrable_exp_neg_mul_sq (show 0 < b by unfold b; positivity)
  have disj : (t : Set ℤ).Pairwise (Function.onFun Disjoint I) := by
    intro i _ j _ h
    apply Set.disjoint_left.mpr
    rintro x ⟨il, iu⟩ ⟨jl, ju⟩
    rcases lt_or_gt_of_ne h with e | e
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith
  unfold mass
  rw [← sum_div, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ ∑ a ∈ t, ∫ x in I a, exp (-b * x^2) := sum_le_sum fun a _ => cell _ _
    _ = ∫ x in ⋃ a ∈ t, I a, exp (-b*x^2) :=
      (integral_biUnion_finset t (fun _ _ => measurableSet_Ioc) disj
        (fun _ _ => hi.integrableOn)).symm
    _ ≤ ∫ x : ℝ, exp (-b*x^2) := setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    _ = _ := by rw [integral_gaussian]; unfold b; congr 1; rw [one_div, div_inv_eq_mul]; ring

variable {α : Type*} {q : ℕ}

def Prior (a : α → Fin q → ℤ) (x y : α) (i : Fin q) := ∀ j < i, a x j = a y j

/-- Each leaf is counted once. The weights may be different at every node. -/
theorem kraft (a : α → Fin q → ℤ) (w : α → Fin q → ℤ → ℝ)
    (hn : ∀ x i j, 0 ≤ w x i j) (hw : ∀ x i t, (∑ j ∈ t, w x i j) ≤ 1)
    (hp : ∀ x y i, Prior a x y i → w x i = w y i)
    (T : Finset α) (inj : Set.InjOn a T) :
    (∑ x ∈ T, ∏ i, w x i (a x i)) ≤ 1 := by
  classical
  suffices aux : ∀ (I : Finset (Fin q)) (S : Finset α), S ⊆ T →
      (∀ x ∈ S, ∀ y ∈ S, ∀ j ∉ I, a x j = a y j) →
      (∑ x ∈ S, ∏ j ∈ I, w x j (a x j)) ≤ 1 from
    aux univ T Subset.rfl (by simp)
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro S sub eq
    rcases I.eq_empty_or_nonempty with hi|hi
    · subst I
      have hcard : S.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
        inj (sub hx) (sub hy) (funext fun j => eq x hx y hy j (notMem_empty _))
      simpa using hcard
    rcases S.eq_empty_or_nonempty with hs|⟨y,hy⟩
    · simp [hs]
    let i := I.min' hi
    have mem : i ∈ I := min'_mem _ _
    let f := fun x => a x i
    rw [← sum_fiberwise_of_maps_to (t := S.image f) (g := f) (fun x h => mem_image_of_mem f h)]
    apply le_trans _ (hw y i (S.image f))
    apply sum_le_sum
    intro k _
    let U := S.filter fun x => f x = k
    have bound : (∑ x ∈ U, ∏ j ∈ I.erase i, w x j (a x j)) ≤ 1 := by
      apply ih _ (erase_ssubset mem) U ((filter_subset _ _).trans sub)
      intro x hx z hz j hj
      obtain ⟨hx', ex⟩ := mem_filter.mp hx
      obtain ⟨hz', ez⟩ := mem_filter.mp hz
      by_cases h : j = i
      · subst j; exact ex.trans ez.symm
      exact eq x hx' z hz' j fun hj' => hj (mem_erase.mpr ⟨h, hj'⟩)
    apply le_trans _ ((mul_le_mul_of_nonneg_left bound (hn y i k)).trans_eq (mul_one _))
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx', ex⟩ := mem_filter.mp hx
    have e := hp x y i fun j hj => eq x hx' y hy j fun h => hj.not_ge (min'_le _ _ h)
    rw [← mul_prod_erase _ _ mem, e, show a x i = k from ex]

end OneMax.Local
