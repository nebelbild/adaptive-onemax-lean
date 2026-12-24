import OneMax.Randomized
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! From a finite-budget probability bound to a lower bound on expected cost. -/

noncomputable section
namespace OneMax
open Real Filter
open scoped Topology ENNReal

def binaryLog (n : ℕ) : ℝ := log n / log 2
def horizon (c : ℝ) (n : ℕ) : ℕ := ⌊c * n / binaryLog n⌋₊

private lemma ln2 : 0 < log 2 := log_pos (by norm_num)

private lemma large : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) ∧ 1 < log n := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (hn.eventually (eventually_gt_atTop 1)).and
    ((tendsto_log_atTop.comp hn).eventually (eventually_gt_atTop 1))

/-- Rounding the query budget loses at most `log₂ n / n` after normalization. -/
theorem horizon_rate (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (horizon c n : ℝ) * log n / n) atTop (𝓝 (c * log 2)) := by
  have hz : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have bounds : ∀ᶠ n : ℕ in atTop,
      c * log 2 - log n / n ≤ (horizon c n : ℝ) * log n / n ∧
      (horizon c n : ℝ) * log n / n ≤ c * log 2 := by
    filter_upwards [large] with n h
    have hn : 0 < (n : ℝ) := by linarith [h.1]
    have hl : 0 < log n := by linarith [h.2]
    have hb : 0 < binaryLog n := div_pos hl ln2
    have eq : c * n / binaryLog n * log n / n = c * log 2 := by
      unfold binaryLog
      field_simp
    have lo : c * n / binaryLog n - 1 ≤ (horizon c n : ℝ) :=
      sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have hi : (horizon c n : ℝ) ≤ c * n / binaryLog n := Nat.floor_le (by positivity)
    constructor
    · have bound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lo hl.le) hn.le
      rwa [sub_mul, one_mul, sub_div, eq] at bound
    · rw [← eq]
      gcongr
  have ht := (tendsto_const_nhds (x := c * log 2)).sub hz
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

private def overhead (n : ℕ) : ℝ :=
  (1 + log 4) / log n + 1/2 + log (log n) / log n

private lemma overhead_limit : Tendsto overhead atTop (𝓝 (1/2)) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  simpa only [zero_add, add_zero] using
    (((hl.const_div_atTop (1 + log 4)).add (tendsto_const_nhds (x := (1:ℝ)/2))).add ht)

/-- Estimate the base in the regime `q * (log n)^2 ≥ n`. -/
private lemma base_log {n q : ℕ} (hn : 1 < (n : ℝ)) (hl : 1 < log n)
    (hq : 0 < q) (hs : (n : ℝ) ≤ q * log n ^ 2) :
    log (exp 1 * (3 + n / √(q : ℝ))) ≤ log n * overhead n := by
  have hp : 0 < (n : ℝ) := by linarith
  have ht : 0 < log n := by linarith
  have hs' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq ht.le] at hs'
  have b : (n : ℝ) / √(q : ℝ) ≤ √(n : ℝ) * log n := by
    apply (div_le_iff₀ (by positivity : 0 < √(q : ℝ))).mpr
    calc
      _ = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hp.le).symm
      _ ≤ √(n : ℝ) * (√(q : ℝ) * log n) := by gcongr
      _ = _ := by ring
  have hb : 1 ≤ √(n : ℝ) * log n :=
    one_le_mul_of_one_le_of_one_le (by simpa using Real.sqrt_le_sqrt hn.le) hl.le
  calc
    _ ≤ log (exp 1 * (4 * √(n : ℝ) * log n)) := by
      apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_sqrt hp.le]
      unfold overhead
      field_simp
      ring

theorem exponent {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (cap n (horizon c n) : ℝ) ≤ exp (((c/2 + δ) * log 2) * n) := by
  have hr := horizon_rate c hc
  have hh := hr.mul overhead_limit
  have gap : c * log 2 * (1/2) < (c/2 + δ) * log 2 := by
    linarith [mul_pos hd ln2]
  have lp : 0 < c * log 2 := mul_pos hc ln2
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large, hh.eventually_lt_const gap,
    hr.eventually_const_lt (half_lt_self lp),
    (hl.const_div_atTop 1).eventually_lt_const (half_pos lp)] with n h hu hlo hsmall
  have hn : 0 < (n : ℝ) := by linarith [h.1]
  have ht : 0 < log n := by linarith [h.2]
  let q := horizon c n
  have hlo' : 1 / log n < (q : ℝ) * log n / n := hsmall.trans hlo
  have hs : (n : ℝ) ≤ q * log n ^ 2 := by
    rw [div_lt_div_iff₀ ht hn] at hlo'
    nlinarith
  have hq : 0 < q := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hs
    simp at hs
    rw [hs] at hn
    simp at hn
  apply (cap_exp n hq).trans
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  apply (mul_le_mul_of_nonneg_left (base_log h.1 h.2 hq hs) (Nat.cast_nonneg q)).trans
  change (q : ℝ) * log n / n * overhead n < (c / 2 + δ) * log 2 at hu
  rw [div_mul_eq_mul_div, div_lt_iff₀ hn] at hu
  exact le_of_eq_of_le (by ring) hu.le

/-- The subcritical probability bound holds for all algorithms beyond a common
dimension threshold. -/
theorem subcritical {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Randomized n,
      A.uniformHit (horizon c n) ≤ (2 : ℝ) ^ ((c/2 - 1 + δ) * n) := by
  filter_upwards [exponent hc hd] with n h
  intro A
  apply le_trans (div_le_div_of_nonneg_right (A.sum_hit_le _) (by positivity))
  apply le_trans (div_le_div_of_nonneg_right h (by positivity))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have two : (2 : ℝ) ^ n = exp (n * log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [two, ← Real.exp_sub]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- For c < d < 2 the probability of a hit by `⌊d * n / log₂ n⌋` tends to zero
uniformly over algorithms. -/
theorem lower_eventually {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * n / binaryLog n) ≤ complexity n := by
  obtain ⟨d, hcd, hd⟩ := exists_between hc2
  let δ := (2 - d) / 4
  let r := log 2 * (d/2 - 1 + δ)
  have hδ : 0 < δ := by unfold δ; linarith
  have hr : r < 0 := mul_neg_of_pos_of_neg ln2 (by unfold δ; linarith)
  have hit := subcritical (hc.trans hcd) hδ
  have ht : Tendsto (fun n : ℕ => exp (r * n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hr)
  have hf := (horizon_rate d (hc.trans hcd)).mul ((tendsto_const_nhds (x := 1)).sub ht)
  rw [sub_zero, mul_one] at hf
  filter_upwards [large, hit, hf.eventually_const_lt (mul_lt_mul_of_pos_right hcd ln2)]
    with n hn hhit hl
  have hn' : 0 < (n : ℝ) := by linarith [hn.1]
  have hp : 0 < log n := by linarith [hn.2]
  apply le_iInf
  intro A
  refine le_trans ?_ (A.expected_lower (horizon d n))
  apply ENNReal.ofReal_le_ofReal
  have hA := hhit A
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc] at hA
  change A.uniformHit _ ≤ exp (r * n) at hA
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hA 1) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div, lt_div_iff₀ hn'] at hl
  unfold binaryLog
  rw [div_div_eq_mul_div, div_le_iff₀ hp]
  linarith

theorem leading_two :
    (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ =>
      complexity n * ENNReal.ofReal (binaryLog n / n)) atTop := by
  let b := liminf (fun n : ℕ =>
    complexity n * ENNReal.ofReal (binaryLog n / n)) atTop
  by_contra! bad
  have hb : b < ENNReal.ofReal 2 := by norm_num; exact bad
  have hfin := ne_top_of_lt hb
  obtain ⟨c, hbc, hc⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hb)
  have hc0 := ENNReal.toReal_nonneg.trans_lt hbc
  have key : ENNReal.ofReal c ≤ b := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [large, lower_eventually hc0 hc] with n hn h
    have hn' : 0 < (n : ℝ) := by linarith [hn.1]
    have hl : 0 < binaryLog n := div_pos (by linarith [hn.2]) ln2
    calc
      _ = ENNReal.ofReal (c * n / binaryLog n) * ENNReal.ofReal (binaryLog n / n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul' h le_rfl
  exact hbc.not_ge ((ENNReal.ofReal_le_iff_le_toReal hfin).mp key)

end OneMax
