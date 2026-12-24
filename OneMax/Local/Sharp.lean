import OneMax.Local.Prefix

noncomputable section
namespace OneMax.Local
open Real Filter Paper
open scoped Topology
variable {n q : ℕ} {c : ℝ}

def hitBest (n q : ℕ) := ⨆ A : Randomized n, A.uniformHit q

lemma hitBest_le {x : ℝ} (h : ∀ A : Randomized n, A.uniformHit q ≤ x) : hitBest n q ≤ x := by
  letI : Nonempty (Randomized n) := ⟨asTree (deterministic (fun _ => none))⟩
  exact ciSup_le h

lemma hit_le_best (A : Randomized n) (q : ℕ) : A.uniformHit q ≤ hitBest n q := by
  apply le_ciSup _ A
  exact ⟨(cap n q : ℝ)/2^n, Set.forall_mem_range.mpr fun D =>
    div_le_div_of_nonneg_right (D.sum_hit_le _) (by positivity)⟩

lemma cap_ratio (hc : 0 < c) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (cap n (horizon c n):ℝ)/2^n ≤ (2 : ℝ) ^ ((c/2 - 1 + δ) * n) := by
  filter_upwards [OneMax.exponent hc hd] with n h
  apply le_trans (div_le_div_of_nonneg_right h (by positivity))
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have two : (2 : ℝ) ^ n = exp (n * log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [two, ← Real.exp_sub]
  exact le_of_eq (congrArg Real.exp (by ring))

def powerRate (V : ℕ → ℕ → ℝ) (c : ℝ) (n : ℕ) := log (V n (horizon c n)) / log 2 / n

lemma available (V : ℕ → ℕ → ℝ)
    (compile : ∀ {n q} (T : Static n), T.count+1 ≤ q → (T.successes.card:ℝ)/2^n ≤ V n q) (hc : 0 < c) (hc' : c < 2)
    {a : ℝ} (h : a < -1+c/2) :
    ∀ᶠ n in atTop, 0 < V n (horizon c n) ∧ a < powerRate V c n := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show max 0 (1+a) < c/2 by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hp,hh⟩ := max_lt_iff.mp hρ
  have ht : 2*ρ < c := by linarith
  have hl := (growing.const_div_atTop 2).eventually_lt_const (by linarith : 0 < ρ-(1+a))
  filter_upwards [prefix_plan hp ht (by linarith),eventually_gt_atTop 0,hl] with n hr hn hsmall
  obtain ⟨T,ht',hs⟩ := hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let m := ⌊ρ*n⌋₊
  have hb : (2:ℝ)^m/2^n ≤ V n (horizon c n) :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity))
      (compile T ht')
  have hz : 0 < (2:ℝ)^m/2^n := by positivity
  refine ⟨hz.trans_le hb,?_⟩
  have hlog := log_le_log hz hb
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
  have hml : ρ*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hn'] at hsmall
  have hy : a*n < (m:ℝ)-n := by linarith
  rw [powerRate,lt_div_iff₀ hn',lt_div_iff₀ ln2]
  linarith [mul_lt_mul_of_pos_right hy ln2]

/-- The same exponent bounds apply to identification and to the first scored hit
after compiling the respective policies. -/
theorem prefix_exponent (V : ℕ → ℕ → ℝ)
    (count : ∀ n q, V n q ≤ (cap n q:ℝ)/2^n)
    (compile : ∀ {n q} (T : Static n), T.count+1 ≤ q → (T.successes.card:ℝ)/2^n ≤ V n q)
    (hc : 0 < c) (hc' : c < 2) :
    (∀ᶠ n in atTop, 0 < V n (horizon c n)) ∧
    Tendsto (powerRate V c) atTop (𝓝 (-1+c/2)) := by
  have pos := (available V compile hc hc' (by linarith : -1 < -1+c/2)).mono fun _ h => h.1
  refine ⟨pos,tendsto_order.mpr ⟨fun a h => (available V compile hc hc' h).mono
    fun _ h' => h'.2, ?_⟩⟩
  intro a h
  let ε := (a-(-1+c/2))/2
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [cap_ratio hc he,pos,eventually_gt_atTop 0] with n ht hz hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx := Real.log_le_log hz ((count _ _).trans ht)
  rw [Real.log_rpow (by norm_num)] at hx
  rw [powerRate, div_lt_iff₀ hn',div_lt_iff₀ ln2]
  apply hx.trans_lt
  have h₀ : c/2 - 1 + ε < a := by unfold ε; linarith
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₀ hn') ln2]

theorem sharp (hc : 0 < c) (hc' : c < 2) :
    (∀ᶠ n in atTop, 0 < hitBest n (horizon c n)) ∧
    Tendsto (powerRate hitBest c) atTop (𝓝 (-1+c/2)) := by
  refine prefix_exponent hitBest
    (fun _ _ => hitBest_le fun A => div_le_div_of_nonneg_right (A.sum_hit_le _) (by positivity))
    ?_ hc hc'
  intro n q T hq
  obtain ⟨A,hA⟩ := can_hit T hq
  exact hA.trans (hit_le_best A _)

end OneMax.Local
