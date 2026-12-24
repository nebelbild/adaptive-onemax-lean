import OneMax.Local.SinglePanel
import OneMax.Local.Charges

noncomputable section
namespace OneMax.Local.Panels
open Real Finset Filter
open scoped Classical Topology

variable {d c ρ h : ℝ} {n : ℕ}

def cut (n : ℕ) (h : ℝ) := ⌈(n:ℝ)/h^8⌉₊

lemma valid (hh : 2 ≤ h) (hs : 64*scale ≤ h) (hn : h^8 ≤ (n:ℝ)) :
    Shape n (width h) (groups n h) (cut n h) := by
  have hp : 0 < h := by linarith
  have h1 : 1 ≤ h := by linarith
  have h2 : 1 ≤ h^2 := one_le_pow₀ h1
  have h8 : 2*h^2 ≤ h^8 := by
    have h3 : h^3 ≤ h^8 := pow_le_pow_right₀ h1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg h)]
  have hk : h^2 ≤ (width h:ℝ) := Nat.le_ceil _
  have hk' : (0:ℝ) < width h := by linarith
  have hw : (width h:ℝ) ≤ 2*h^2 := by
    have : (width h:ℝ) < h^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨by exact_mod_cast hk', covers_all n h hp, ?_, ?_, ?_⟩
  · have ht : (groups n h:ℝ) < (n:ℝ)/width h + 1 := Nat.ceil_lt_add_one (by positivity)
    have le := (lt_div_iff₀ hk').mp (show (groups n h:ℝ)-1 < (n:ℝ)/width h by linarith)
    exact_mod_cast (show (groups n h:ℝ) * width h ≤ 2 * n by linarith)
  · exact Nat.ceil_le.mpr (div_le_self (by positivity) (one_le_pow₀ h1))
  intro d hd
  have hδ := (lt_div_iff₀ (show 0 < h^8 by positivity)).mp (Nat.lt_ceil.mp hd)
  have mul (x : ℝ) (hx : x ≤ h^8) : d*x ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d)).trans hδ.le
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show 2*(d:ℝ) ≤ n by rw [mul_comm]; exact mul 2 (by linarith))
  · exact_mod_cast mul _ (hw.trans h8)
  rw [mul_comm (8*scale),mul_assoc]
  apply mul
  have sp : 0 < scale := by unfold scale; positivity
  calc
    _ ≤ 8*scale*(2*h^2)^3 := by gcongr
    _ = 64*scale*(h^2)^3 := by ring
    _ ≤ h^2*(h^2)^3 := by gcongr; nlinarith
    _ = _ := by ring

lemma query_count (hd : 0 < d) (hh : 1 ≤ h) (he : 20 ≤ (c-d)*h)
    (hn : h^4 ≤ (n:ℝ)) :
    tests n h d + 6*(groups n h + 1) ≤ ⌊c*n/h⌋₊ := by
  have hp : 0 < h := by linarith
  have h1 : 1 ≤ h^2 := one_le_pow₀ hh
  have h2 : h^2 ≤ (n:ℝ) := by nlinarith
  have h3 : 1 ≤ (n:ℝ)/h^2 := (one_le_div (by positivity)).mpr h2
  have hk : h^2 ≤ (width h:ℝ) := Nat.le_ceil _
  have hk' : (0:ℝ) < width h := by linarith
  have hg : (groups n h:ℝ) ≤ 2*(n/h^2) := by
    have : (groups n h:ℝ) < (n:ℝ)/width h + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hk]
  have hj : (tests n h d:ℝ) < d*n/h+1 := Nat.ceil_lt_add_one (by positivity)
  have hv : 20*(n/h^2) ≤ (c*n/h) - (d*n/h) := by
    field_simp; nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]
  apply Nat.le_floor
  push_cast
  linarith

lemma charge_seven (hc : 0 < c) (B : Caps) (hn : 0 < n) (hb : B.allows n) (ht : uniformSize B n)
    (ha : 16 ≤ B.a n) (hh : 8*c ≤ B.h n) (hp : 0 < B.h n)
    {j : ℕ} (hj : j ≤ B.budget c n) :
    j*⌊B.a n⌋₊+7*spanTime n ≤ B.B ∧ j*⌊B.a n⌋₊+7*n ≤ B.P ∧ j*⌊B.a n⌋₊+7*n ≤ B.w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := zero_lt_one.trans_le (B.one hn hb)
  have hq : (j:ℝ) ≤ c*n/B.h n := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have hq' : (j:ℝ) ≤ n/8 := hq.trans ((div_le_iff₀ hp).mpr (by nlinarith))
  have hx : (j:ℝ) * ⌊B.a n⌋₊ ≤ (n:ℝ)/8 * B.a n :=
    mul_le_mul hq' (Nat.floor_le h₂.le) (by positivity) (by positivity)
  have hw : ((j*⌊B.a n⌋₊+7*n:ℕ):ℝ) ≤ (B.a n-1)*n := by push_cast; nlinarith
  refine ⟨?_, (physical B hn _ hw).2⟩
  have hB : B.a n*(n:ℝ) ≤ B.B := (le_div_iff₀ hn').mp
    ((min_le_right ..).trans (min_le_left ..))
  have hT : 32*n*log n ≤ (B.B:ℝ) := Nat.ceil_le.mp ht
  have ln := Real.log_nonneg h1
  have hs : (spanTime n:ℝ) < 3*n*log n+1 := Nat.ceil_lt_add_one (by positivity)
  have hmin : (16:ℝ) ≤ n := ha.trans (B.size n)
  have hbase : (256:ℝ) ≤ B.B := by nlinarith
  have : (j:ℝ)*⌊B.a n⌋₊+7*(spanTime n:ℝ) ≤ B.B := by linarith
  exact_mod_cast this

lemma beats_eight {k : ℝ} (hk : 0 < k) :
    ∀ᶠ h : ℝ in atTop, 16*h^8 ≤ exp (k*h) := by
  have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
    (tendsto_id.const_mul_atTop hk)
  filter_upwards [hu.eventually_lt_const (by positivity : 0 < k^8/16)] with h hh
  change (k*h)^8 * exp (-(k*h)) < k^8/16 at hh
  rw [exp_neg,← div_eq_mul_inv, div_lt_iff₀ (exp_pos _),mul_pow] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < k^8)
  linarith

lemma distant {r : ℝ} (B : Caps) (hn : 0 < n) (hb : B.allows n)
    (hh : 0 < B.h n) (hk : 16*(B.h n)^8 ≤ exp ((log 2-2*r)*B.h n)) :
    16*(n:ℝ) ≤ exp (-(r*B.h n))^2 * cut n (B.h n) * (⌊B.a n⌋₊+1 : ℝ) := by
  have h1 : 16*(B.h n)^8 ≤ exp (-(r*B.h n))^2 * B.a n := by
    rw [← exp_h B hn hb,sq,← exp_add,← exp_add]
    convert hk using 2
    ring
  have h2 : (n:ℝ)/(B.h n)^8 ≤ cut n (B.h n) := Nat.le_ceil _
  have h3 := (Nat.lt_floor_add_one (B.a n)).le
  have ha := zero_lt_one.trans_le (B.one hn hb)
  calc
    _ = (16*(B.h n)^8)*((n:ℝ)/(B.h n)^8) := by field_simp
    _ ≤ _ := by
      apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
      rw [mul_right_comm]
      gcongr

end OneMax.Local.Panels
