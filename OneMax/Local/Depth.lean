import OneMax.Local.CoinAverage
import OneMax.Local.ErrorLimit

noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

attribute [local instance] Weigh.space Weigh.prob

/-- Minimum worst-case depth for adaptive weighing and minimum number of fixed masks.
The final guess is free in both models. -/
def adaptiveDepth (n : ℕ) :=
  ⨅ T : {T : ScaleRun n // ∀ z, T.wins z}, ⨆ z, T.val.τ z

def fixedDepth (n : ℕ) : ℝ≥0∞ :=
  ⨅ q : ℕ, ⨅ (_ : ∃ (X : Fin q → Bits n) (d : List ℤ → Bits n),
    ∀ z, (trialScale X d).wins z), (q:ℝ≥0∞)

lemma depths (n : ℕ) : avgCost n ≤ coinCost n 0 ∧ coinCost n 0 ≤ adaptiveDepth n ∧
    adaptiveDepth n ≤ fixedDepth n := by
  refine ⟨le_iInf fun A => (iInf_le Weigh.average A).trans ?_, le_iInf fun T => ?_, ?_⟩
  · rw [Weigh.average, ENNReal.div_le_iff (by positivity) (by finiteness)]
    have h := sum_le_card_nsmul univ A.expected A.worst (fun z _ => le_iSup _ z)
    simpa only [card_univ, bits_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using h
  · let A : Weigh n 0 := {
      Tape := Unit
      μ := Measure.dirac ()
      run := fun _ => T.val
      halts := fun _ _ => MeasurableSet.of_discrete
      correct := fun _ => MeasurableSet.of_discrete
      good := fun z => by simp [T.property z] }
    apply (iInf_le Weigh.worst A).trans
    apply iSup_le
    intro z
    apply le_trans _ (le_iSup T.val.τ z)
    change (∫⁻ _ : Unit, T.val.τ z ∂Measure.dirac ()) ≤ _
    simp
  apply le_iInf
  intro q
  apply le_iInf
  rintro ⟨X,d,h⟩
  apply iInf_le_of_le ⟨trialScale X d,h⟩
  exact iSup_le fun _ => le_rfl

lemma fixed_bound (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, fixedDepth n ≤ horizon c n := by
  filter_upwards [prefix_plan zero_lt_one (show 2*(1:ℝ)<c by linarith) le_rfl] with n h
  obtain ⟨T,ht,hs⟩ := h
  obtain ⟨d,hd⟩ := scale_exact T (by simpa using hs)
  exact iInf_le_of_le (T.count+1) (iInf_le_of_le ⟨panels T,d,hd⟩ (Nat.cast_le.mpr ht))

def units (f : ℕ → ℝ≥0∞) (n : ℕ) := f n * ENNReal.ofReal (binaryLog n / n)

theorem depths_limit {f : ℕ → ℝ≥0∞} (low : ∀ n, avgCost n ≤ f n)
    (high : ∀ n, f n ≤ fixedDepth n) : Tendsto (units f) atTop (𝓝 2) := by
  have h : (2:ℝ≥0∞) ≤ liminf avgUnits atTop := avg_lower
  apply tendsto_of_le_liminf_of_limsup_le
    (h.trans (liminf_le_liminf (Filter.Eventually.of_forall fun n =>
      mul_le_mul' (low n) (le_refl (ENNReal.ofReal (binaryLog n / n))))))
  by_contra! bad
  obtain ⟨x,hx,hx'⟩ := exists_between bad
  have hfin := ne_top_of_lt hx'
  have hx2 : (2:ℝ) < x.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0:ℝ) ≤ 2) hfin).mp (by norm_num; exact hx)
  obtain ⟨c,hc,hc'⟩ := exists_between hx2
  apply hx'.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [(horizon_units (show 0 < c by linarith)).eventually_lt_const hc',fixed_bound hc]
    with n hq h'
  apply (mul_le_mul' ((high n).trans h') le_rfl).trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal hfin]
  exact hq.le

/-- The four weighing costs have the same leading term. -/
theorem binary_weighing :
    Tendsto (units avgCost) atTop (𝓝 2) ∧
    Tendsto (units fun n => coinCost n 0) atTop (𝓝 2) ∧
    Tendsto (units adaptiveDepth) atTop (𝓝 2) ∧
    Tendsto (units fixedDepth) atTop (𝓝 2) := by
  have top (n) := (depths n).2.1.trans (depths n).2.2
  have full (n) := (depths n).1.trans (top n)
  exact ⟨depths_limit (fun _ => le_rfl) full,
    depths_limit (fun n => (depths n).1) top,
    depths_limit (fun n => (depths n).1.trans (depths n).2.1) (fun n => (depths n).2.2),
    depths_limit full (fun _ => le_rfl)⟩

end OneMax.Local
