import OneMax.Local.Attain
noncomputable section
namespace OneMax.Local
open Real Filter
open scoped Topology
variable {r : Rule} {b : ℕ → Caps} {δ c : ℝ}

def rateAt (G : Games r b) (c : ℝ) (n : ℕ) :=
  log ((G n).V ((b n).budget c n)) / log 2 / n

theorem attainable_exponent (G : Games r b) (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 0 < c) (hc' : c < 2)
    {a : ℝ} (h : a < -1+c/2) :
    ∀ᶠ n in atTop, 0 < (G n).V ((b n).budget c n) ∧ a < rateAt G c n := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show max 0 (1+a) < c/2 by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hp,hh⟩ := max_lt_iff.mp hρ
  have ht : 2*ρ < c := by linarith
  obtain ⟨h₀,hu⟩ := nearly G S.toRegime (fun h => (S.coin h).2) hp ht
    (by norm_num : (0:ℝ) ≤ 1/2) (fun _ => by norm_num)
  have hl := (growing.const_div_atTop 2).eventually_lt_const (by linarith : 0 < ρ-(1+a))
  filter_upwards [(grows_h ha).eventually (eventually_ge_atTop h₀),hu,
    eventually_gt_atTop 0,hl] with n hg hB hn hsmall
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let m := ⌊ρ*n⌋₊
  have hm : (m:ℝ) ≤ ρ*n := Nat.floor_le (by positivity)
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by nlinarith)
  have hb := hB hg m hmn hm
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hb
  have hz : 0 < (2:ℝ)^m*(1/2)/2^n := by positivity
  refine ⟨hz.trans_le hb,?_⟩
  have hlog := log_le_log hz hb
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_div (by norm_num) (by norm_num), log_one] at hlog
  have hml : ρ*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hn'] at hsmall
  have hy : a*n < (m:ℝ)-1-n := by linarith
  rw [rateAt,lt_div_iff₀ hn',lt_div_iff₀ ln2]
  linarith [mul_lt_mul_of_pos_right hy ln2]

/-- Success exponent for a family of local games. -/
theorem game_success_exponent (G : Games r b) (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 0 < c) (hc' : c < 2) :
    (∀ᶠ n in atTop, 0 < (G n).V ((b n).budget c n)) ∧
    Tendsto (rateAt G c) atTop (𝓝 (-1+c/2)) := by
  have pos := (attainable_exponent G S ha hc hc' (by linarith : -1 < -1+c/2)).mono fun _ h => h.1
  refine ⟨pos,tendsto_order.mpr ⟨fun a h => (attainable_exponent G S ha hc hc' h).mono
    fun _ h' => h'.2, ?_⟩⟩
  intro a h
  let ε := (a-(-1+c/2))/2
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [exponent_ceiling S.toRegime ha hc he,pos,eventually_gt_atTop 0] with n ht hz hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx := Real.log_le_log hz (((G n).ceiling hn ht.1).trans ht.2.2)
  rw [Real.log_rpow (by norm_num)] at hx
  rw [rateAt, div_lt_iff₀ hn',div_lt_iff₀ ln2]
  apply hx.trans_lt
  have h₀ : c/2 - 1 + ε < a := by unfold ε; linarith
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₀ hn') ln2]

end OneMax.Local
