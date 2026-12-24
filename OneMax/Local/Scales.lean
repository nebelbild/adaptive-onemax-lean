import OneMax.Local.Gaussian
import OneMax.Local.Residual

noncomputable section
namespace OneMax.Local
open Real Finset Submodule
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℕ}

private lemma leaf (_hq : 0 < q) (R s Δ : ℝ) (hs : 0 < s)
    (he : (q:ℝ)*s = R + q/12) (hΔ : 0 < Δ)
    (a : Fin q → ℤ) (p D : Fin q → ℝ)
    (hd : ∀ i, 1 ≤ D i) (hv : (∏ i, D i) ≤ Δ^q)
    (bound : ∑ i, ((a i:ℝ)-p i)^2 / D i ≤ R) :
    1 ≤ (∏ i, mass s (D i) (p i) (a i)) * (2*π*exp 1*Δ*s)^((q:ℝ)/2) := by
  have pos (i) : 0 < D i := zero_lt_one.trans_le (hd i)
  let f i := -(1/(2*s*D i)) * (((a i:ℝ)-p i)^2 + 1/12)
  have e : -(q:ℝ)/2 ≤ ∑ i, f i := by
    have h1 : ∑ i, (((a i:ℝ)-p i)^2 / D i + 1/12 / D i) ≤ (q:ℝ)*s := by
      rw [sum_add_distrib, he]
      refine add_le_add bound ?_
      calc
        _ ≤ ∑ _ : Fin q, (1:ℝ)/12 := sum_le_sum fun i _ =>
          div_le_self (by norm_num) (hd i)
        _ = _ := by simp; ring
    have hh (i) : f i = -1/(2*s) * (((a i:ℝ)-p i)^2 / D i + 1/12 / D i) := by
      unfold f; ring
    simp_rw [hh]
    rw [← mul_sum]
    have neg : -1/(2*s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    apply le_trans _ (mul_le_mul_of_nonpos_left h1 neg)
    exact le_of_eq (by field_simp)
  unfold mass
  rw [prod_div_distrib, ← Real.exp_sum, Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.rpow_natCast]
  change 1 ≤ exp (∑ i, f i) / _ * _
  have den : 0 < ∏ i, √(2*π*s*D i) := prod_pos fun i _ => by have := pos i; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ den, one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [← prod_pow]
  simp_rw [fun i => Real.sq_sqrt (show 0 ≤ 2*π*s*D i by have := pos i; positivity)]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow (exp _) _ 2, ← pow_mul,
    mul_comm q 2, pow_mul, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2*π*s)^q)).trans
  apply le_of_eq
  rw [← Real.exp_nat_mul, ← mul_pow, show 2*π*exp 1*Δ*s = exp 1 * (2*π*s*Δ) by ring,
    mul_pow (exp 1), ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  rw [show (↑(2:ℕ):ℝ) * (-(q:ℝ)/2) + q * 1 = 0 by push_cast; ring, Real.exp_zero, one_mul]

/-- The centered form of the transcript bound uses R for the squared radius. -/
theorem scales [Fintype α] (hq : 0 < q) {R Δ : ℝ} (hR : 0 ≤ R) (hΔ : 0 < Δ)
    (z : α → E) (X : α → Fin q → E) (a : α → Fin q → ℤ)
    (D : α → Fin q → ℝ) (hz : ∀ x, ‖z x‖^2 ≤ R)
    (pred : ∀ x y i, Prior a x y i → X x i = X y i ∧ D x i = D y i ∧
      (a x i:ℝ) - ⟪X x i,z x⟫ = (a y i:ℝ) - ⟪X y i,z y⟫)
    (hd : ∀ x i, max 1 (‖res (X x) i‖^2) ≤ D x i)
    (hv : ∀ x, (∏ i, D x i) ≤ Δ^q) (inj : Function.Injective a) :
    (Fintype.card α : ℝ) ≤ (2*π*exp 1*Δ*(R/q+1/12))^((q:ℝ)/2) := by
  classical
  let p x i := (a x i:ℝ) - ⟪res (X x) i, z x⟫
  let s := R / q + 1/12
  have hs : 0 < s := by dsimp [s]; positivity
  have d1 x i := (le_max_left _ _).trans (hd x i)
  have hp (x y i) (h : Prior a x y i) : p x i = p y i := by
    have prev (j) (hj : j < i) := pred x y j fun k hk => h k (hk.trans hj)
    have pe : past (X x) i = past (X y) i := congrArg (span ℝ)
      (Set.image_congr fun j hj => (prev j hj).1)
    have inner_eq (w : E) (hw : w ∈ past (X x) i) : ⟪w,z x⟫ = ⟪w,z y⟫ := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        obtain ⟨ex, _, e⟩ := prev j hj
        rw [← ex, h j hj] at e
        exact sub_right_inj.mp e
      | zero => simp
      | add _ _ _ _ e f => rw [inner_add_left, inner_add_left, e, f]
      | smul _ _ _ e => rw [real_inner_smul_left, real_inner_smul_left, e]
    obtain ⟨ex, _, e⟩ := pred x y i h
    dsimp [p, res]
    rw [inner_sub_left, inner_sub_left, inner_eq _ (pmem _ _), pe, ex]
    rw [ex] at e
    linarith
  let w x i := mass s (D x i) (p x i)
  have hw := kraft a w (by intros; unfold w mass; positivity)
    (fun x i => mass_sum s _ _ hs (zero_lt_one.trans_le (d1 x i)))
    (by intro x y i h; dsimp [w]; rw [hp x y i h, (pred x y i h).2.1]) univ inj.injOn
  let N := (2*π*exp 1*Δ*s)^((q:ℝ)/2)
  change _ ≤ N
  apply le_trans _ ((mul_le_mul_of_nonneg_right hw (show 0 ≤ N by unfold N; positivity)).trans_eq
    (one_mul _))
  rw [sum_mul, ← Nat.card_eq_fintype_card]
  have one : (Nat.card α : ℝ) = ∑ _ : α, (1:ℝ) := by simp [Nat.card_eq_fintype_card]
  rw [one]
  apply sum_le_sum
  intro x _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  apply leaf hq R s Δ hs (by unfold s; field_simp) hΔ _ _ _ (d1 x) (hv x)
  simp only [p, sub_sub_cancel]
  exact (weighted_bessel _ _ (fun _ _ h => res_orth _ h)
    (fun i => zero_lt_one.trans_le (d1 x i)) (fun i => (le_max_right _ _).trans (hd x i))
    (z x)).trans (hz x)

end OneMax.Local
