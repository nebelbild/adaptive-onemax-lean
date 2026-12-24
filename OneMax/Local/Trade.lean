import OneMax.Local.Exponent
noncomputable section
namespace OneMax.Local
open Real Filter
open scoped Topology
variable {r : Rule} {b : ℕ → Caps} {δ : ℝ}

lemma floor_pos (G : Games r b) (S : Setup r b δ) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n in atTop, p ≤ (G n).V ((G n).star δ) := by
  let p := (1-δ)/2
  have hp : 0 < p := by unfold p; linarith [S.small_error]
  refine ⟨p,hp,?_⟩
  filter_upwards [base_close G S hp,S.legal] with n hb hl
  have h := ((G n).least S.nonneg).1.2
  apply le_trans _ h
  have := hb.trans ((G n).mono hl.1)
  unfold p at *
  linarith

def cost (G : Games r b) (δ : ℝ) (n : ℕ) :=
  ((G n).star δ:ℝ)*(b n).h n/n

theorem trade_limit (G : Games r b) (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) :
    Tendsto (cost G δ) atTop (𝓝 2) := by
  have put (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n => ((b n).budget c n:ℝ)*(b n).h n/n) atTop (𝓝 c) := by
    apply (local_rate S.toRegime ha hc).congr'
    exact Eventually.of_forall fun n => by dsimp only; ring
  have h₁ := (grows_h ha).eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro a h
    obtain ⟨c,hc,hc'⟩ := exists_between (show max 0 a < (2:ℝ) by simp [h])
    obtain ⟨hc,hh⟩ := max_lt_iff.mp hc
    obtain ⟨p,hp,hpos⟩ := floor_pos G S
    filter_upwards [sharp_floor S.toRegime ha hp hc hc',hpos,
      exponent_ceiling S.toRegime ha hc zero_lt_one,h₁,eventually_gt_atTop 0,
      (put c hc).eventually_const_lt hh] with n hu hv hq ht hn hs
    have hstar : (b n).budget c n ≤ (G n).star δ := by
      by_contra! hbad
      exact (hu.not_ge ((hv.trans ((G n).mono hbad.le)).trans ((G n).ceiling hn hq.1)))
    apply hs.trans_le
    unfold cost
    gcongr
  intro a h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  obtain ⟨h₀,h₀'⟩ := enough G S hc
  filter_upwards [h₀',(grows_h ha).eventually (eventually_ge_atTop h₀),h₁,
    (put c (by linarith)).eventually_lt_const hc'] with n hu hv ht hs
  have := hu hv
  apply lt_of_le_of_lt _ hs
  unfold cost
  gcongr

lemma size_log {n : ℕ} {B : Caps} (hn : 0 < n) (hb : B.allows n) :
    log (2+B.a n) ≤ log 3 + log 2 * B.h n := by
  rw [Caps.h,mul_div_cancel₀ _ ln2.ne']
  have ha := B.one hn hb
  have hp := zero_lt_one.trans_le ha
  rw [← log_mul (by norm_num) hp.ne']
  exact log_le_log (by positivity) (by linarith)

def orderCost (G : Games r b) (δ : ℝ) (n : ℕ) :=
  ((G n).star δ:ℝ)*(log (2+(b n).a n)/log 2)/n

lemma order_low (G : Games r b) (S : Setup r b δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d ≤ orderCost G δ n := by
  obtain ⟨p,hp,hv⟩ := floor_pos G S
  obtain ⟨d,hd,ht⟩ := order_floor S.toRegime hp
  refine ⟨d/log 2,div_pos hd ln2,?_⟩
  have hl : Tendsto (fun n : ℕ => log n/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp growing
  have h := (growing.const_div_atTop (log 3)).add hl
  rw [zero_add] at h
  filter_upwards [hv,ht,S.legal,h.eventually_lt_const hd,eventually_gt_atTop 0] with n h₁ h₂ hb hs hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < (G n).star δ := by
    by_contra! hbad
    have hf := h₂ 1 (by decide)
      ((h₁.trans ((G n).mono (by omega))).trans ((G n).ceiling hn (by decide)))
    rw [Nat.cast_one,one_mul] at hf
    have hu := size_log hn hb
    rw [Caps.h,mul_div_cancel₀ _ ln2.ne'] at hu
    have hm := Real.log_le_log (zero_lt_one.trans_le ((b n).one hn hb)) ((b n).size n)
    rw [← add_div,div_lt_iff₀ hn'] at hs
    linarith
  have hc := h₂ _ hq (h₁.trans ((G n).ceiling hn hq))
  rw [orderCost,le_div_iff₀ hn']
  have := ln2
  field_simp
  linarith


lemma order_high (G : Games r b) (S : Setup r b δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, orderCost G δ n ≤ D := by
  obtain ⟨h₀,h⟩ := enough G S (by norm_num : (2:ℝ)<3)
  let A := max 3 h₀
  have hA : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (le_max_left ..)
  have hl : 0 < log 3 := log_pos (by norm_num)
  have h2 := ln2
  refine ⟨(log 3 + log 2*A)/log 2,by positivity,?_⟩
  filter_upwards [h,S.legal,star_linear G S,eventually_gt_atTop 0] with n he hb hs hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : ((G n).star δ:ℝ) ≤ n := by exact_mod_cast hs
  have ht : ((G n).star δ:ℝ)*(b n).h n ≤ n*A := by
    rcases le_or_gt ((b n).h n) A with hh|hh
    · exact mul_le_mul hq hh (div_nonneg (log_nonneg ((b n).one hn hb)) h2.le) hn'.le
    have h₁ : 0 < (b n).h n := hA.trans hh
    have h₂ : ((G n).star δ:ℝ) ≤ 3*n/(b n).h n :=
      (Nat.cast_le.mpr (he ((le_max_right ..).trans hh.le))).trans (Nat.floor_le (by positivity))
    exact ((le_div_iff₀ h₁).mp h₂).trans (by
      rw [mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) hn'.le)
  rw [orderCost,div_le_iff₀ hn']
  field_simp
  linarith [mul_le_mul_of_nonneg_left (size_log hn hb)
    (Nat.cast_nonneg ((G n).star δ)), mul_le_mul_of_nonneg_right hq hl.le,
    mul_le_mul_of_nonneg_left ht h2.le]

/-- Two-sided bounds on query cost for arbitrary sequences of budgets. -/
theorem game_query_complexity (G : Games r b) (S : Setup r b δ) :
    (∃ d D : ℝ, 0 < d ∧ 0 < D ∧
      ∀ᶠ n in atTop, d ≤ orderCost G δ n ∧ orderCost G δ n ≤ D) ∧
    (Tendsto (fun n => (b n).a n) atTop atTop →
      Tendsto (cost G δ) atTop (𝓝 2)) := by
  obtain ⟨d,hd,h₁⟩ := order_low G S
  obtain ⟨D,hD,h₂⟩ := order_high G S
  exact ⟨⟨d,D,hd,hD,h₁.and h₂⟩,trade_limit G S⟩

end OneMax.Local
