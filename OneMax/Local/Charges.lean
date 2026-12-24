import OneMax.Local.Uniform
noncomputable section
namespace OneMax.Local

open Real Filter
open scoped Topology

variable {d c ρ h : ℝ} {n : ℕ}

def width (h : ℝ) := ⌈h^2⌉₊
def groups (n : ℕ) (h : ℝ) := ⌈(n:ℝ)/width h⌉₊
def errors (n : ℕ) (h : ℝ) := ⌈(n:ℝ)/h^4⌉₊
def tests (n : ℕ) (h d : ℝ) := ⌈d*n/h⌉₊
def spanTime (n : ℕ) := ⌈3*n*log n⌉₊

lemma covers_all (n : ℕ) (h : ℝ) (hp : 0 < h) : n ≤ groups n h * width h := by
  have hk : 0 < width h := Nat.ceil_pos.mpr (by positivity)
  have hk' : (0:ℝ) < width h := by exact_mod_cast hk
  have hh : (n:ℝ) ≤ (groups n h:ℝ) * width h :=
    (div_le_iff₀ hk').mp (Nat.le_ceil _)
  exact_mod_cast hh

lemma test_count (hd : 0 < d) (hh : 1 ≤ h) (he : 12 ≤ (c-d)*h)
    (hn : h^4 ≤ (n:ℝ)) :
    tests n h d + (groups n h + 1) + 2*(errors n h * width h) ≤ ⌊c*n/h⌋₊ := by
  have hp : 0 < h := by linarith
  have h1 : 1 ≤ h^2 := one_le_pow₀ hh
  have h2 : h^2 ≤ (n:ℝ) := by nlinarith
  have h3 : 1 ≤ (n:ℝ)/h^2 := (one_le_div (by positivity)).mpr h2
  have hk : h^2 ≤ (width h:ℝ) := Nat.le_ceil _
  have hk' : (0:ℝ) < width h := by linarith
  have hk₂ : (width h:ℝ) ≤ 2*h^2 := by
    have : (width h:ℝ) < h^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hs : (errors n h:ℝ) ≤ 2*(n/h^4) := by
    have : (errors n h:ℝ) < n/h^4+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(one_le_div (by positivity : 0 < h^4)).mpr hn]
  have hs' : (errors n h:ℝ)*width h ≤ 4*(n/h^2) := by
    apply (mul_le_mul hs hk₂ hk'.le (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have hg : (groups n h:ℝ) ≤ 2*(n/h^2) := by
    have : (groups n h:ℝ) < (n:ℝ)/width h + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hk]
  have hj : (tests n h d:ℝ) < d*n/h+1 := Nat.ceil_lt_add_one (by positivity)
  have hv : 12*(n/h^2) ≤ (c*n/h) - (d*n/h) := by
    field_simp; nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]
  apply Nat.le_floor
  push_cast
  linarith

def uniformSize (B : Caps) (n : ℕ) := ⌈32*n*log n⌉₊ ≤ B.B

theorem charges (hc : 0 < c) (B : Caps) (hn : 0 < n) (hb : B.allows n) (ht : uniformSize B n)
    (ha : 8 ≤ B.a n) (hh : 4*c ≤ B.h n) (hp : 0 < B.h n)
    {j : ℕ} (hj : j ≤ B.budget c n) :
    j*⌊B.a n⌋₊+3*spanTime n ≤ B.B ∧ j*⌊B.a n⌋₊+3*n ≤ B.P ∧ j*⌊B.a n⌋₊+3*n ≤ B.w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := zero_lt_one.trans_le (B.one hn hb)
  have hq : (j:ℝ) ≤ c*n/B.h n := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have hq' : (j:ℝ) ≤ n/4 := hq.trans ((div_le_iff₀ hp).mpr (by nlinarith))
  have hx : (j:ℝ) * ⌊B.a n⌋₊ ≤ (n:ℝ)/4 * B.a n :=
    mul_le_mul hq' (Nat.floor_le h₂.le) (by positivity) (by positivity)
  have hw : ((j*⌊B.a n⌋₊+3*n:ℕ):ℝ) ≤ (B.a n-1)*n := by push_cast; nlinarith
  refine ⟨?_, (physical B hn _ hw).2⟩
  have hB : B.a n*(n:ℝ) ≤ B.B := (le_div_iff₀ hn').mp
    ((min_le_right ..).trans (min_le_left ..))
  have hT : 32*n*log n ≤ (B.B:ℝ) := Nat.ceil_le.mp ht
  have ln := Real.log_nonneg h1
  have hs : (spanTime n:ℝ) < 3*n*log n+1 := Nat.ceil_lt_add_one (by positivity)
  have : (j:ℝ)*⌊B.a n⌋₊+3*(spanTime n:ℝ) ≤ B.B := by nlinarith
  exact_mod_cast this


theorem beats_poly {k : ℝ} (hk : 0 < k) :
    ∀ᶠ h : ℝ in atTop, 16*h^4 ≤ exp (k*h) := by
  have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_id.const_mul_atTop hk)
  filter_upwards [hu.eventually_lt_const (by positivity : 0 < k^4/16)] with h hh
  change (k*h)^4 * exp (-(k*h)) < k^4/16 at hh
  rw [exp_neg,← div_eq_mul_inv, div_lt_iff₀ (exp_pos _),mul_pow] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < k^4)
  linarith

theorem gap_size {r : ℝ} (B : Caps) (hn : 0 < n) (hb : B.allows n)
    (hh : 0 < B.h n) (hk : 16*(B.h n)^4 ≤ exp ((log 2-2*r)*B.h n)) :
    16*(n:ℝ) ≤ exp (-(r*B.h n))^2 * errors n (B.h n) * (⌊B.a n⌋₊+1 : ℝ) := by
  have h1 : 16*(B.h n)^4 ≤ exp (-(r*B.h n))^2 * B.a n := by
    rw [← exp_h B hn hb,sq,← exp_add,← exp_add]
    convert hk using 2
    ring
  have h2 : (n:ℝ)/(B.h n)^4 ≤ errors n (B.h n) := Nat.le_ceil _
  have h3 := (Nat.lt_floor_add_one (B.a n)).le
  have ha := zero_lt_one.trans_le (B.one hn hb)
  calc
    _ = (16*(B.h n)^4)*((n:ℝ)/(B.h n)^4) := by field_simp
    _ ≤ _ := by
      apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
      rw [mul_right_comm]
      gcongr

lemma risk {ρ r : ℝ} (_hd : 0 < d) (hl : 0 < r) (hh : 0 < h)
    {m : ℕ} (hm : (m:ℝ) ≤ ρ*n) :
    (2:ℝ)^m * exp (-(r*h))^tests n h d ≤ exp ((ρ*log 2 - r*d)*n) := by
  rw [← exp_nat_mul, show (2:ℝ)^m = exp (m*log 2) by rw [exp_nat_mul, exp_log (by norm_num)],
    ← exp_add, exp_le_exp]
  have ht : d*n/h ≤ (tests n h d:ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hh] at ht
  linarith [mul_le_mul_of_nonneg_right hm ln2.le, mul_le_mul_of_nonneg_left ht hl.le]

end OneMax.Local
