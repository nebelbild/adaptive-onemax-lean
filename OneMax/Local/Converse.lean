import OneMax.Local.Caps
noncomputable section
namespace OneMax.Local
open Real Filter
open scoped Topology

variable {b : ℕ → Caps}

structure Regime (b : ℕ → Caps) : Prop where
  legal : ∀ᶠ n in atTop, (b n).allows n
  small : Tendsto (fun n => log (((b n).H n)) / n) atTop (𝓝 0)

lemma growing : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

lemma overhead (L : Regime b) :
    Tendsto (fun n : ℕ => log (((n:ℝ)+1)*((b n).H n))/n) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_atTop_add_const_right _ 1 growing)
  have b' : Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (growing.const_div_atTop 1)
  have h := (a.mul b').add L.small
  rw [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hH : (0:ℝ) < ((b n).H n) := by exact_mod_cast (b n).H_pos n
  rw [Real.log_mul (by positivity) (by positivity)]
  field_simp

lemma grows_h (ha : Tendsto (fun n => (b n).a n) atTop atTop) :
    Tendsto (fun n => (b n).h n) atTop atTop :=
  (tendsto_log_atTop.comp ha).atTop_div_const ln2

lemma sublinear_h (L : Regime b) :
    Tendsto (fun n => (b n).h n / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp growing
  have hh := h.div_const (log 2)
  rw [zero_div] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [L.legal, eventually_gt_atTop 0] with n hl hn
    exact div_nonneg (div_nonneg (log_nonneg ((b n).one hn hl)) ln2.le) (by positivity)
  filter_upwards [L.legal, eventually_gt_atTop 0] with n hl hn
  rw [Caps.h, div_right_comm]
  have := ln2
  have ha := zero_lt_one.trans_le ((b n).one hn hl)
  gcongr
  exact (b n).size n

variable {c : ℝ}

lemma local_rate (L : Regime b) (ha : Tendsto (fun n => (b n).a n) atTop atTop)
    (hc : 0 < c) :
    Tendsto (fun n => ((b n).budget c n:ℝ) / n * (b n).h n) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds (x := c)).sub (sublinear_h L)
  rw [sub_zero] at h
  have bound : ∀ᶠ n in atTop, c - (b n).h n / n ≤ ((b n).budget c n:ℝ) / n * (b n).h n ∧
      ((b n).budget c n:ℝ) / n * (b n).h n ≤ c := by
    filter_upwards [(grows_h ha).eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with n hh hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hlo : c*n/(b n).h n - 1 ≤ ((b n).budget c n:ℝ) :=
      sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have hhi : ((b n).budget c n:ℝ) ≤ c*n/(b n).h n := Nat.floor_le (by positivity)
    field_simp at hlo hhi ⊢
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)

lemma sublinear_q (L : Regime b) (ha : Tendsto (fun n => (b n).a n) atTop atTop)
    (hc : 0 < c) :
    Tendsto (fun n => ((b n).budget c n:ℝ) / n) atTop (𝓝 0) := by
  apply ((local_rate L ha hc).div_atTop (grows_h ha)).congr'
  filter_upwards [(grows_h ha).eventually (eventually_gt_atTop 0)] with n hh
  exact mul_div_cancel_right₀ _ hh.ne'


/-- Upper bound on the success probability below the threshold. -/
theorem exponent_ceiling (L : Regime b) (ha : Tendsto (fun n => (b n).a n) atTop atTop)
    (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, let q := (b n).budget c n; 0 < q ∧ q ≤ n ∧ upper n q 1 ((b n).M n) ((b n).H n) ≤ (2:ℝ)^((c/2-1+ε)*n) := by
  have hr := local_rate L ha hc
  have hs := sublinear_q L ha hc
  have t := (((tendsto_const_nhds (x := -log 2)).add (overhead L)).add
    ((hr.mul_const (log 2)).div_const 2)).add (red_zero.1.tendsto.comp hs)
  rw [red_zero.2] at t
  have gap : -log 2 + 0 + c*log 2/2 + 0 < log 2 * (c/2-1+ε) := by
    linarith [mul_pos ln2 he]
  filter_upwards [L.legal, eventually_gt_atTop 0, hr.eventually_const_lt hc,
    hs.eventually_lt_const zero_lt_one, t.eventually_lt_const gap] with n hl hn hpos hsmall h
  let q := (b n).budget c n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := by
    by_contra! he'
    change 0 < (q:ℝ)/n * (b n).h n at hpos
    simp [Nat.eq_zero_of_le_zero he'] at hpos
  have hqn : q ≤ n := by
    have : (q:ℝ) < n := (div_lt_one hn').mp hsmall
    exact_mod_cast this.le
  refine ⟨hq, hqn, ?_⟩
  let p := upper n q 1 ((b n).M n) ((b n).H n)
  change p ≤ _
  rcases le_or_gt p 0 with hp|hp
  · exact hp.trans (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), ← Real.log_le_iff_le_exp hp]
  have hx := normalized (b n) hn hq hqn hl hp le_rfl
  have hx' : log p / n ≤ log 2 * (c/2-1+ε) := by
    apply hx.trans
    change -log 2 + log (((n:ℝ)+1)*((b n).H n))/n + (q:ℝ)/n*(b n).h n*log 2/2 +
      redundancy (q/n) < _ at h
    rw [mul_assoc ((q:ℝ)/n), Caps.h, div_mul_cancel₀ _ ln2.ne'] at h
    exact h.le
  rw [div_le_iff₀ hn', mul_assoc] at hx'
  exact hx'


/-- Query lower bound for success probability bounded away from zero. -/
theorem order_floor (L : Regime b) {p : ℝ} (hp : 0 < p) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ q, 0 < q →
      p ≤ upper n q 1 ((b n).M n) ((b n).H n) → d*n ≤ q*log (2+(b n).a n) := by
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp red_zero.1 (log 2 / 4) (by have := ln2; positivity)
  let d := min (log 2 / 2) (r * log 2)
  have hd : 0 < d := by unfold d; have := ln2; positivity
  refine ⟨d, hd, ?_⟩
  have h₀ := (overhead L).sub (growing.const_div_atTop (log p))
  rw [sub_zero] at h₀
  filter_upwards [L.legal, eventually_gt_atTop 0,
    h₀.eventually_lt_const (by have := ln2; positivity : 0 < log 2/4)] with n hl hn h
  intro q hq hu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha := (b n).one hn hl
  have hh : log 2 ≤ log (2+(b n).a n) := Real.log_le_log (by norm_num) (by linarith)
  by_contra! bad
  have hs : (q:ℝ) / n < r := by
    apply (div_lt_iff₀ hn').mpr
    apply lt_of_mul_lt_mul_right _ ln2.le
    calc
      _ ≤ (q:ℝ) * log (2+(b n).a n) := by gcongr
      _ < d*n := bad
      _ ≤ _ := by unfold d; nlinarith [min_le_right (log 2 / 2) (r * log 2)]
  have hqn : q ≤ n := by
    suffices (q:ℝ) < n by exact_mod_cast this.le
    apply lt_of_mul_lt_mul_right _ ln2.le
    have : d ≤ log 2/2 := min_le_left ..
    nlinarith [ln2]
  have hr₀ := hr' (x := (q:ℝ)/n) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hs)
  rw [red_zero.2, Real.dist_eq, sub_zero] at hr₀
  have hle : (q:ℝ)/n * log ((b n).a n) < log 2 / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn']
    apply lt_of_le_of_lt _ (bad.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) hn'.le))
    have hx : 0 < (b n).a n := zero_lt_one.trans_le ha
    gcongr
    linarith
  change log (((n:ℝ)+1)*((b n).H n))/n - log p/n < log 2/4 at h
  linarith [normalized (b n) hn hq hqn hl hp hu, (abs_lt.mp hr₀).2, ln2]

theorem sharp_floor (L : Regime b) (ha : Tendsto (fun n => (b n).a n) atTop atTop)
    {p : ℝ} (hp : 0 < p) (hc : 0 < c) (hc' : c < 2) :
    ∀ᶠ n in atTop, upper n ((b n).budget c n) 1 ((b n).M n) ((b n).H n) < p := by
  let ε := (2-c)/4
  have he : 0 < ε := by unfold ε; linarith
  have hr : log 2 * (c/2-1+ε) < 0 := mul_neg_of_pos_of_neg ln2 (by unfold ε; linarith)
  have ht : Tendsto (fun n : ℕ => exp (log 2 * (c/2-1+ε) * n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (growing.const_mul_atTop_of_neg hr)
  filter_upwards [exponent_ceiling L ha hc he, ht.eventually_lt_const hp] with n h hn
  apply h.2.2.trans_lt
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← mul_assoc]
  exact hn

end OneMax.Local
