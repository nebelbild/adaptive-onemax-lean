import OneMax.Adaptive
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! First-hit probabilities and expected query costs under private randomization. -/

noncomputable section
namespace OneMax
open MeasureTheory Finset
open scoped ENNReal Classical

variable {n : ℕ}

def firstHit (A : Policy n) (z : Bits n) : ℝ≥0∞ :=
  ⨅ k : ℕ, if Hit A z k then (k : ℝ≥0∞) else ⊤

theorem firstHit_le (A : Policy n) (z : Bits n) (q : ℕ) :
    firstHit A z ≤ q ↔ Hit A z q := by
  constructor
  · intro h
    by_contra hn
    have hb : ((q+1 : ℕ) : ℝ≥0∞) ≤ firstHit A z := by
      apply le_iInf
      intro k
      split_ifs with hk
      · have : q + 1 ≤ k := Nat.lt_of_not_ge fun h' => hn (hit_mono hk h')
        exact_mod_cast this
      · exact le_top
    have h' : q+1 ≤ q := by exact_mod_cast hb.trans h
    omega
  · intro h
    exact iInf_le_of_le q (by simp [h])

theorem never_hit (A : Policy n) (z : Bits n) :
    firstHit A z = ⊤ ↔ ∀ q, ¬ Hit A z q := by
  constructor
  · intro h q hh
    have le := (firstHit_le A z q).mpr hh
    rw [h] at le
    exact ENNReal.natCast_ne_top _ (top_unique le)
  · intro h
    simp [firstHit, h]

/-- A random tape selects a deterministic policy. -/
structure Randomized (n : ℕ) where
  Tape : Type
  [space : MeasurableSpace Tape]
  μ : Measure Tape
  [prob : IsProbabilityMeasure μ]
  run : Tape → Policy n
  measurable : ∀ z q, MeasurableSet {ω | Hit (run ω) z q}

attribute [local instance] Randomized.space Randomized.prob

namespace Randomized
variable (A : Randomized n)

def event (z : Bits n) (q : ℕ) : Set A.Tape := {ω | firstHit (A.run ω) z ≤ q}

lemma event_meas (z : Bits n) (q : ℕ) : MeasurableSet (A.event z q) := by
  simp only [event, firstHit_le]
  exact A.measurable z q

theorem time_meas (z : Bits n) : Measurable fun ω => firstHit (A.run ω) z :=
  Measurable.iInf fun q =>
    Measurable.ite (A.measurable z q) measurable_const measurable_const

def uniformHit (q : ℕ) : ℝ := (∑ z, A.μ.real (A.event z q)) / (2 : ℝ) ^ n

def expected (z : Bits n) : ℝ≥0∞ := ∫⁻ ω, firstHit (A.run ω) z ∂A.μ

def meanCost : ℝ≥0∞ := (∑ z, A.expected z) / (2 : ℝ≥0∞) ^ n

def worstCost : ℝ≥0∞ := ⨆ z, A.expected z

theorem worst_attained : ∃ z, A.worstCost = A.expected z := by
  obtain ⟨z, hz⟩ := Finite.exists_max A.expected
  exact ⟨z, le_antisymm (iSup_le hz) (le_iSup _ _)⟩

lemma sum_hit_le (q : ℕ) : (∑ z, A.μ.real (A.event z q)) ≤ cap n q := by
  let f := fun z => (A.event z q).indicator (1 : A.Tape → ℝ≥0∞)
  have hf (z : Bits n) : Measurable (f z) :=
    measurable_const.indicator (A.event_meas z q)
  have pt (ω : A.Tape) : (∑ z, f z ω) ≤ cap n q := by
    simp only [f, Set.indicator, event, Set.mem_setOf_eq, firstHit_le, Pi.one_apply, sum_boole]
    exact_mod_cast hits_per_tape (A.run ω) q
  have le : (∑ z, A.μ (A.event z q)) ≤ (cap n q : ℝ≥0∞) := by
    calc
      _ = ∑ z, ∫⁻ ω, f z ω ∂A.μ :=
        sum_congr rfl fun z _ => (lintegral_indicator_one (A.event_meas z q)).symm
      _ = ∫⁻ ω, ∑ z, f z ω ∂A.μ := (lintegral_finset_sum _ (fun z _ => hf z)).symm
      _ ≤ ∫⁻ _ω, (cap n q : ℝ≥0∞) ∂A.μ := lintegral_mono pt
      _ = _ := by simp
  have conv := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) le
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ENNReal.toReal_natCast] at conv
  exact conv

/-- Finite-budget hit bound for arbitrary dimension and query count. -/
theorem finite_hit (q : ℕ) :
    A.uniformHit q ≤ (2 : ℝ) ^ q / 2 ^ n *
      ((q + ⌊((n : ℝ) * Real.sqrt q + q) / 2⌋₊).choose q : ℝ) := by
  apply le_trans (div_le_div_of_nonneg_right (A.sum_hit_le q) (by positivity))
  unfold cap
  push_cast
  exact le_of_eq (by ring)

lemma tail_lower (z : Bits n) (q : ℕ) :
    ENNReal.ofReal ((q : ℝ) * A.μ.real (A.event z q)ᶜ) ≤ A.expected z := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ← setLIntegral_const,
    ← lintegral_indicator (A.event_meas z q).compl]
  apply lintegral_mono
  intro ω
  by_cases h : ω ∈ A.event z q
  · simp [h]
  · have ht : ¬ firstHit (A.run ω) z ≤ q := h
    simpa [h] using (le_of_not_ge ht)

theorem average_lower (q : ℕ) :
    ENNReal.ofReal ((q : ℝ) * (1 - A.uniformHit q)) ≤ A.meanCost := by
  have hsum : (∑ z, (q : ℝ) * A.μ.real (A.event z q)ᶜ) =
      q * ((2 : ℝ)^n - ∑ z, A.μ.real (A.event z q)) := by
    simp only [← mul_sum, measureReal_compl (A.event_meas _ _), measureReal_univ_eq_one,
      sum_sub_distrib, sum_const, card_univ, bits_card, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  have h : (q : ℝ) * (1 - A.uniformHit q) =
      (∑ z, (q : ℝ) * A.μ.real (A.event z q)ᶜ) / 2 ^ n := by
    rw [hsum, uniformHit]
    field_simp
  rw [h, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (by positivity) measureReal_nonneg)]
  rw [show ENNReal.ofReal 2 = 2 by norm_num]
  exact ENNReal.div_le_div_right (sum_le_sum fun z _ => A.tail_lower z q) _

theorem mean_le_worst : A.meanCost ≤ A.worstCost := by
  rw [meanCost, ENNReal.div_le_iff (by positivity) (by finiteness)]
  have h := sum_le_card_nsmul univ A.expected A.worstCost (fun z _ => le_iSup _ z)
  simpa only [card_univ, bits_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using h

theorem expected_lower (q : ℕ) :
    ENNReal.ofReal ((q : ℝ) * (1 - A.uniformHit q)) ≤ A.worstCost :=
  (A.average_lower q).trans A.mean_le_worst

end Randomized

def complexity (n : ℕ) : ℝ≥0∞ := ⨅ A : Randomized n, A.worstCost

end OneMax
