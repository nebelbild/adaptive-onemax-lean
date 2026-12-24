import OneMax.Local.Decoder
import OneMax.Local.ErrorBound

noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

attribute [local instance] Weigh.space Weigh.prob

/-- A coin toss chooses between weighing and an immediate guess. -/
lemma early_guess (hd : 0 ≤ δ) (hd' : δ < 1) (X : Fin q → Bits n) (d : List ℤ → Bits n)
    (ok : ∀ z, (trialScale X d).wins z) :
    coinCost n δ ≤ ENNReal.ofReal (1-δ) * q := by
  let P := (ENNReal.ofReal δ) • Measure.dirac false +
    (ENNReal.ofReal (1-δ)) • Measure.dirac true
  have h0 : 0 ≤ 1-δ := by linarith
  haveI : IsProbabilityMeasure P := ⟨by
    simp [P,← ENNReal.ofReal_add hd h0]⟩
  let F := trialScale (n := n) (q := 0) Fin.elim0 (fun _ => zeroBits n)
  let run : Bool → ScaleRun n := fun b => if b then trialScale X d else F
  let W : Weigh n δ := {
    Tape := Bool
    μ := P
    run := run
    halts := fun _ _ => Set.toFinite _ |>.measurableSet
    correct := fun _ => Set.toFinite _ |>.measurableSet
    good := fun z => by
      apply le_trans _ (measureReal_mono (μ := P)
        (show {true} ⊆ {b | (run b).wins z} by simpa [run] using ok z))
      simp [Measure.real,P,ENNReal.toReal_ofReal h0] }
  apply le_trans (iInf_le Weigh.worst W)
  refine iSup_le fun z => ?_
  change (∫⁻ b, (run b).τ z ∂P) ≤ _
  simp [P,lintegral_add_measure,lintegral_smul_measure,run,F,trialScale]

lemma coin_upper (hd : 0 ≤ δ) (hd' : δ < 1) (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, coinCost n δ ≤ ENNReal.ofReal (1-δ) * horizon c n := by
  filter_upwards [prefix_plan zero_lt_one (show 2*(1:ℝ)<c by linarith) le_rfl] with n h
  obtain ⟨T,ht,hs⟩ := h
  obtain ⟨d,hdc⟩ := scale_exact T (by simpa using hs)
  exact (early_guess hd hd' (panels T) d hdc).trans
    (mul_le_mul' le_rfl (Nat.cast_le.mpr ht))

/-- Worst-case expected weighing cost at error tolerance `δ` per target. -/
theorem stopping_with_error (hd : 0 ≤ δ) (hd' : δ < 1) :
    Tendsto (weighRate δ) atTop (𝓝 (ENNReal.ofReal (2*(1-δ)))) := by
  apply tendsto_of_le_liminf_of_limsup_le (error_lower hd')
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  have hp : 0 < 1-δ := by linarith
  have hfin := ne_top_of_lt hx'
  have hx2 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).mp hx
  obtain ⟨c,hc,hc'⟩ := exists_between ((lt_div_iff₀ hp).mpr hx2)
  have hv := (horizon_units (show 0 < c by linarith)).mul_const (1-δ)
  apply hx'.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hv.eventually_lt_const ((lt_div_iff₀ hp).mp hc'),coin_upper hd hd' hc]
    with n hv' hh
  unfold weighRate
  apply (mul_le_mul' hh le_rfl).trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hp.le,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal hfin]
  exact le_of_eq_of_le (by ring) hv'.le

end OneMax.Local
