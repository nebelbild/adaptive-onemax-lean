import OneMax.Local.Weigh
noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

attribute [local instance] Weigh.space Weigh.prob

lemma cost_of_delay (A : Weigh n δ) (q : ℕ) (z : Bits n) (x : ℝ)
    (hx : x ≤ 1-δ-A.μ.real (A.fast z q)) :
    ENNReal.ofReal (q*x) ≤ A.expected z := by
  let D := {ω | (A.run ω).τ z ≤ q}
  have sub : {ω | (A.run ω).wins z} ⊆ (A.fast z q) ∪ Dᶜ :=
    fun ω h => if hd : ω ∈ D then Or.inl ⟨h,hd⟩ else Or.inr hd
  have lo := (A.good z).trans ((measureReal_mono sub).trans (measureReal_union_le _ _))
  apply le_trans (b := ENNReal.ofReal (q * A.μ.real Dᶜ))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ← setLIntegral_const,
    ← lintegral_indicator (show MeasurableSet Dᶜ from (A.halts z q).compl)]
  apply lintegral_mono
  intro ω
  by_cases h : ω ∈ D
  · simp [h]
  · have ht : ¬ (A.run ω).τ z ≤ q := h
    simpa [h] using (le_of_not_ge ht)

theorem coin_lower (q n : ℕ) (δ : ℝ) :
    ENNReal.ofReal (q*(1-δ-(cap n q : ℝ)/2^n)) ≤ coinCost n δ := by
  apply le_iInf
  intro A
  obtain ⟨z,hz⟩ : ∃ z, A.μ.real (A.fast z q) ≤ (cap n q : ℝ)/2^n := by
    by_contra! h
    have h' := (sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i).trans_le (A.sum_fast q)
    rw [sum_const,card_univ,bits_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)] at h'
    exact lt_irrefl _ h'
  apply le_trans _ (le_iSup A.expected z)
  exact cost_of_delay A q z _ (sub_le_sub_left hz _)

lemma horizon_units (hc : 0 < c) :
    Tendsto (fun n : ℕ => (horizon c n:ℝ) * (binaryLog n / n)) atTop (𝓝 c) := by
  have ht := (horizon_rate c hc).div_const (log 2)
  rw [mul_div_cancel_right₀ _ ln2.ne'] at ht
  convert ht using 1
  ext n
  unfold binaryLog
  ring

lemma cap_vanish (hc : 0 < c) (hc' : c < 2) :
    Tendsto (fun n : ℕ => (cap n (horizon c n):ℝ)/2^n) atTop (𝓝 0) := by
  let η := (2-c)/4
  let r := log 2 * (c/2-1+η)
  have he : 0 < η := by unfold η; linarith
  have hr : r < 0 := mul_neg_of_pos_of_neg ln2 (by unfold η; linarith)
  have ht : Tendsto (fun n : ℕ => exp (r * n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [OneMax.exponent hc he] with n h
  apply le_trans (div_le_div_of_nonneg_right h (by positivity))
  have two : (2 : ℝ) ^ n = exp (n * log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [two, ← Real.exp_sub]
  exact le_of_eq (congrArg Real.exp (by unfold r; ring))

def weighRate (δ : ℝ) (n : ℕ) := coinCost n δ * ENNReal.ofReal (binaryLog n / n)

lemma delay_limit (f : ℕ → ℝ≥0∞) (hd : δ < 1)
    (lower : ∀ q n : ℕ, ENNReal.ofReal (q*(1-δ-(cap n q : ℝ)/2^n)) ≤ f n) :
    ENNReal.ofReal (2*(1-δ)) ≤ liminf (fun n => f n * ENNReal.ofReal (binaryLog n / n)) atTop := by
  by_contra! bad
  let b := liminf (fun n => f n * ENNReal.ofReal (binaryLog n / n)) atTop
  have hfin := ne_top_of_lt bad
  have hb : b.toReal < 2*(1-δ) := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp bad
  have hp : 0 < 1-δ := by linarith
  obtain ⟨d,hbd,hd'⟩ := exists_between hb
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_iff₀ hp).mpr hd')
  have hdp := ENNReal.toReal_nonneg.trans_lt hbd
  have hc₀ := (div_pos hdp hp).trans hc
  have hl := (horizon_units hc₀).mul ((tendsto_const_nhds (x := 1-δ)).sub (cap_vanish hc₀ hc'))
  rw [sub_zero] at hl
  have key : ENNReal.ofReal d ≤ b := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hl.eventually_const_lt ((div_lt_iff₀ hp).mp hc),eventually_gt_atTop 1]
      with n hh hn
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    have hz : 0 < binaryLog n := div_pos (log_pos hn') ln2
    apply le_trans _ (mul_le_mul' (lower (horizon c n) n)
      (le_refl (ENNReal.ofReal (binaryLog n / n))))
    rw [← ENNReal.ofReal_mul' (div_nonneg hz.le (Nat.cast_nonneg n))]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_le_of_eq hh.le (by ring)
  exact hbd.not_ge ((ENNReal.ofReal_le_iff_le_toReal hfin).mp key)

lemma error_lower (hd : δ < 1) :
    ENNReal.ofReal (2*(1-δ)) ≤ liminf (weighRate δ) atTop :=
  delay_limit (fun n => coinCost n δ) hd (fun q n => coin_lower q n δ)

end OneMax.Local
