import OneMax.Local.Identify

noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

attribute [local instance] Weigh.space Weigh.prob
def Weigh.average (A : Weigh n 0) := (∑ z, A.expected z) / (2:ℝ≥0∞)^n
def avgCost (n : ℕ) := ⨅ A : Weigh n 0, A.average
def avgUnits (n : ℕ) := avgCost n * ENNReal.ofReal (binaryLog n / n)

lemma misses (A : Weigh n 0) (q : ℕ) (z : Bits n) :
    ENNReal.ofReal (q * A.μ.real (A.fast z q)ᶜ) ≤ A.expected z := by
  exact cost_of_delay A q z _ (by
    rw [measureReal_compl (A.fast_meas _ _),measureReal_univ_eq_one,sub_zero])

lemma avg_bound_coin (q n : ℕ) :
    ENNReal.ofReal (q*(1-0-(cap n q : ℝ)/2^n)) ≤ avgCost n := by
  apply le_iInf
  intro A
  have hsum : (∑ z, (q : ℝ) * A.μ.real (A.fast z q)ᶜ) =
      q * ((2 : ℝ)^n - ∑ z, A.μ.real (A.fast z q)) := by
    simp only [← mul_sum, measureReal_compl (A.fast_meas _ _), measureReal_univ_eq_one,
      sum_sub_distrib, sum_const, card_univ, bits_card, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  have h : (q : ℝ) * (1-0-(cap n q : ℝ)/2^n) ≤
      (∑ z, (q : ℝ) * A.μ.real (A.fast z q)ᶜ) / 2 ^ n := by
    rw [hsum,sub_zero]
    apply le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right (A.sum_fast q) (by positivity : (0:ℝ) ≤ 2^n)) 1)
      (Nat.cast_nonneg q))
    exact le_of_eq (by field_simp)
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (by positivity) measureReal_nonneg)]
  rw [show ENNReal.ofReal 2 = 2 by norm_num]
  exact ENNReal.div_le_div_right (sum_le_sum fun z _ => misses A q z) _

lemma avg_lower : (2 : ℝ≥0∞) ≤ liminf avgUnits atTop := by
  simpa only [sub_zero,mul_one,show ENNReal.ofReal 2 = 2 by norm_num,avgUnits] using
    delay_limit avgCost zero_lt_one avg_bound_coin

end OneMax.Local
