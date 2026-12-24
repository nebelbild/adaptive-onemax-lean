import OneMax.Local.Static
noncomputable section
namespace OneMax.Local
open Real Filter
open scoped Topology

lemma power_gap {d η : ℝ} (hn : 0 ≤ d) (hd : d < 1) (he : 0 < η) :
    ∀ᶠ h : ℝ in atTop, (2:ℝ)^⌈d*h⌉₊ * h ≤ η * exp (log 2 * h) := by
  let k := (1-d)*log 2
  have hk : 0 < k := mul_pos (by linarith) ln2
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hk)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const
    (show 0 < η*k/2 by positivity)] with h hp hlim
  change (k*h)^1 * exp (-(k*h)) < _ at hlim
  have hl := ln2
  have hlt : (2:ℝ)^⌈d*h⌉₊ ≤ 2 * exp (log 2*(d*h)) := by
    have hm := Nat.ceil_lt_add_one (show 0 ≤ d*h by positivity)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith
  apply (mul_le_mul_of_nonneg_right hlt hp.le).trans
  rw [show log 2*(d*h) = -(k*h)+log 2*h by unfold k; ring, exp_add]
  have hu : 2 * h * exp (-(k*h)) ≤ η := by
    apply le_of_mul_le_mul_left _ hk
    rw [pow_one] at hlim
    linarith
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hu (exp_pos (log 2*h)).le)

variable {n t m : ℕ}
lemma block_budget (hm : m ≤ n) (ht : 0 < t) :
    ∃ T : Static n, (T.count:ℝ) ≤ 2*(m:ℝ)/t + (2:ℝ)^t + 1 ∧
      T.moves ≤ 2*(m*2^t) + n ∧ 2^m ≤ T.successes.card := by
  let k := t*2^(t-1)
  let N := ⌈(m:ℝ)/k⌉₊
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hk : (0:ℝ) < k := by dsimp [k]; positivity
  have hN : (m:ℝ) ≤ (N:ℝ)*k := (div_le_iff₀ hk).mp (Nat.le_ceil _)
  obtain ⟨T,hq,hw,hs⟩ := static_plan hm (show m ≤ N*k by exact_mod_cast hN)
  refine ⟨T, ?_, hw, hs⟩
  have he : (2:ℝ)^t * t = 2*k := by
    dsimp [k]
    push_cast
    cases t with
    | zero => omega
    | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring
  have hh : (N:ℝ) ≤ (m:ℝ)/k+1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)/k by positivity)).le
  calc
    _ ≤ (N:ℝ)*2^t+1 := by exact_mod_cast hq
    _ ≤ ((m:ℝ)/k+1)*2^t+1 := by gcongr
    _ = _ := by field_simp; linarith [congrArg (fun y : ℝ => (m:ℝ)*y) he]

lemma physical (B : Caps) (hn : 0 < n) (l : ℕ)
    (h : (l:ℝ) ≤ (B.a n - 1)*n) :
    l ≤ B.B ∧ l ≤ B.P ∧ l ≤ B.w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : B.a n ≤ min ((B.B:ℝ)/n) (min ((B.P:ℝ)/n) (1+B.w/n)) := min_le_right ..
  rw [le_min_iff, le_min_iff] at hh
  obtain ⟨hB,hP,hw⟩ := hh
  have hw' : B.a n-1 ≤ (B.w:ℝ)/n := by linarith
  rw [le_div_iff₀ hn'] at hB hP hw'
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (by linarith : (l:ℝ) ≤ B.B)
  · exact_mod_cast (by linarith : (l:ℝ) ≤ B.P)
  exact_mod_cast h.trans hw'


lemma exp_h (B : Caps) (hn : 0 < n) (hb : B.allows n) : exp (log 2 * B.h n) = B.a n := by
  rw [Caps.h, mul_div_cancel₀ _ ln2.ne', exp_log (zero_lt_one.trans_le (B.one hn hb))]

/-- With chosen sites, a fixed tour recovers every target in a subcube of
    dimension `m ≤ ρ * n`. Taking `m = n` and `ρ = 1` covers the cube. -/
theorem chosen {ρ c : ℝ} (hp : 0 < ρ) (hc : 2*ρ < c) :
    ∃ h₀ : ℝ, ∀ (n : ℕ) (B : Caps), 0 < n → B.allows n → h₀ ≤ B.h n →
    ∀ m ≤ n, (m:ℝ) ≤ ρ*n → ∃ T : Static n, T.count ≤ B.budget c n ∧
      T.moves ≤ B.B ∧ T.moves ≤ B.P ∧ T.moves ≤ B.w ∧ 2^m ≤ T.successes.card := by
  have hc' : 0 < c := by linarith
  obtain ⟨d,hd,hd'⟩ := exists_between ((div_lt_one hc').mpr hc)
  have hd₀ : 0 < d := lt_trans (by positivity) hd
  have hd₁ := (div_lt_iff₀ hc').mp hd
  let η := min (1/4) ((c-2*ρ/d)/2)
  have hg : 2*ρ/d < c := (div_lt_iff₀ hd₀).mpr (by linarith)
  have he : 0 < η := lt_min (by norm_num) (by linarith)
  obtain ⟨h₀,hpow⟩ := eventually_atTop.1 (power_gap hd₀.le hd' he)
  refine ⟨max h₀ 1,?_⟩
  intro n B hn hb hh m hm hρ
  obtain ⟨hh,hh₁⟩ := max_le_iff.mp hh
  let h := B.h n
  have hpos : 0 < h := zero_lt_one.trans_le hh₁
  let t := ⌈d*h⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hv : (2:ℝ)^t * h ≤ η * B.a n := by simpa only [exp_h B hn hb] using hpow _ hh
  have h2 : 1 ≤ (2:ℝ)^t := one_le_pow₀ (by norm_num)
  obtain ⟨T,hq,hw,hs⟩ := block_budget hm ht
  have ha : 0 < B.a n := zero_lt_one.trans_le (B.one hn hb)
  have hk : (2:ℝ)^t ≤ B.a n/4 := by
    have aux : η ≤ 1/4 := min_le_left ..
    change 1 ≤ h at hh₁
    nlinarith
  have hT : (T.moves:ℝ) ≤ (B.a n - 1)*n := by
    have hw' : (T.moves:ℝ) ≤ 2*((m:ℝ)*2^t) + n := by exact_mod_cast hw
    have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
    have h1 : 2*(2:ℝ)^t + 1 ≤ B.a n-1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨b₁,b₂,b₃⟩ := physical B hn _ hT
  refine ⟨T, Nat.le_floor ?_, b₁,b₂,b₃,hs⟩
  apply hq.trans
  have h₁ : 2*(m:ℝ)/t ≤ 2*(ρ*n)/(d*h) :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) (Nat.le_ceil _)
  have h₂ : ((2:ℝ)^t+1)*h ≤ (c-2*ρ/d)*n := by
    have ha' := B.size n
    have hu : η ≤ (c-2*ρ/d)/2 := min_le_right ..
    have hle := mul_le_mul hu ha' ha.le (by linarith)
    nlinarith
  rw [le_div_iff₀ hpos]
  have h₃ := mul_le_mul_of_nonneg_right h₁ hpos.le
  rw [show 2*(ρ*n)/(d*h)*h = 2*ρ/d*n by field_simp] at h₃
  linarith

end OneMax.Local
