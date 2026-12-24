import OneMax.Local.Protocol
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace OneMax.Local

open Real Filter
open scoped Topology

/-- One proposal permits at most one change. A cap of B therefore represents an
unlimited change or loss budget. -/
structure Caps where
  B : ℕ
  P : ℕ
  w : ℕ
  hit : Bool

namespace Caps
variable (b : Caps) {n q : ℕ}


def M (n : ℕ) := min b.B (min b.P (n + 2*b.w))
/-- Capacity of the archive of distinct points, including the starting point. -/
def K (n : ℕ) := min (b.B+1) (min ((b.M n + 1)*(n+1)) (2^n))
def H (n : ℕ) := if b.hit then b.K n else 1

lemma K_pos (n : ℕ) : 0 < b.K n := by unfold K; positivity
lemma H_pos (n : ℕ) : 0 < b.H n := by
  unfold H
  split
  · exact b.K_pos _
  exact Nat.one_pos
def a (n : ℕ) : ℝ := min (n:ℝ) (min (b.B/n) (min (b.P/n) (1+b.w/n)))
def h (n : ℕ) : ℝ := log (b.a n) / log 2
def budget (c : ℝ) (n : ℕ) := ⌊c*n/b.h n⌋₊
def allows (n : ℕ) := n ≤ b.B ∧ n ≤ b.P

theorem one (hn : 0 < n) (hb : b.allows n) : 1 ≤ b.a n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine le_min hp (le_min ?_ (le_min ?_ (le_add_of_nonneg_right (by positivity))))
  · rw [one_le_div hn']; exact_mod_cast hb.1
  · rw [one_le_div hn']; exact_mod_cast hb.2

theorem size (n : ℕ) : b.a n ≤ (n:ℝ) := min_le_left _ _

theorem scale_cap (hn : 0 < n) (hq : 0 < q) (hqn : q ≤ n) (hb : b.allows n) :
    min (n:ℝ) (2+(b.M n:ℝ)/q) ≤ 4*b.a n*(n/q) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqn' : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have ha := b.one hn hb
  have ha' : 0 < b.a n := zero_lt_one.trans_le ha
  by_cases hh : (n:ℝ) ≤ b.a n
  · apply (min_le_left ..).trans
    have hc : 1 ≤ (n:ℝ)/q := (one_le_div hq').mpr hqn'
    exact hh.trans (by nlinarith)
  have hM : (b.M n:ℝ) ≤ 2*b.a n*n := by
    have he : b.a n = min ((b.B:ℝ)/n) (min ((b.P:ℝ)/n) (1+(b.w:ℝ)/n)) :=
      min_eq_right (by unfold a at hh; grind)
    have h₀ : ((b.M n:ℝ)/n)/2 ≤ b.a n := by
      rw [he]
      have a1 : (b.M n:ℝ) ≤ b.B := by exact_mod_cast (min_le_left .. : b.M n ≤ b.B)
      have a2 : (b.M n:ℝ) ≤ b.P := by
        exact_mod_cast ((min_le_right ..).trans (min_le_left ..) : b.M n ≤ b.P)
      have a3 : (b.M n:ℝ) ≤ n + 2*(b.w:ℝ) := by
        exact_mod_cast ((min_le_right ..).trans (min_le_right ..) : b.M n ≤ n + 2*b.w)
      refine le_min ?_ (le_min ?_ ?_) <;> field_simp <;> linarith
    field_simp at h₀
    linarith
  apply (min_le_right ..).trans
  field_simp
  nlinarith

end Caps

def redundancy (x : ℝ) : ℝ := x * (log (8*π*exp 1)/2) - x * log x

theorem red_zero : ContinuousAt redundancy 0 ∧ redundancy 0 = 0 := by
  exact ⟨((continuous_id.mul continuous_const).sub continuous_mul_log).continuousAt,
    by simp [redundancy]⟩

lemma ln2 : 0 < log 2 := log_pos (by norm_num)

theorem normalized (b : Caps) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (hqn : q ≤ n)
    (hb : b.allows n) {p : ℝ} (hp : 0 < p) (hu : p ≤ upper n q 1 (b.M n) (b.H n)) :
    log p/n ≤ -log 2 + log (((n:ℝ)+1)*(b.H n))/n + ((q:ℝ)/n)*log (b.a n)/2 +
      redundancy (q/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha : 0 < b.a n := zero_lt_one.trans_le (b.one hn hb)
  have hH : (0:ℝ) < (b.H n) := by exact_mod_cast b.H_pos n
  have hbase : (n:ℝ)/(4*q)+1/12 ≤ n/q := by
    have h : (q:ℝ) ≤ n := by exact_mod_cast hqn
    field_simp; linarith
  have htop : p ≤ ((n:ℝ)+1) * (b.H n) / 2^n *
      (8*π*exp 1*b.a n*((n:ℝ)/q)^2)^((q:ℝ)/2) := by
    apply hu.trans
    unfold upper factor
    rw [Nat.cast_one, mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    calc
      _ ≤ 2*π*exp 1*(4*b.a n*(n/q))*(n/q) := by
        gcongr
        exact b.scale_cap hn hq hqn hb
      _ = _ := by ring
  apply (div_le_div_of_nonneg_right (Real.log_le_log hp htop) hn'.le).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_rpow (by positivity),
    Real.log_mul (x := 8*π*exp 1*b.a n) (by positivity) (by positivity),
    Real.log_mul (x := 8*π*exp 1) (by positivity) (by positivity), Real.log_pow,
    Real.log_div (x := (n:ℝ)) (by positivity) (by positivity), redundancy,
    Real.log_div (x := (q:ℝ)) (by positivity) (by positivity)]
  push_cast
  exact le_of_eq (by field_simp; ring)

end OneMax.Local
