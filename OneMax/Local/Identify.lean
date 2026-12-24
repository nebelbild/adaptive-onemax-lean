import OneMax.Local.Decoder
import OneMax.Local.ErrorBound
import OneMax.Local.Sharp

noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

attribute [local instance] Weigh.space Weigh.prob
def Weigh.fraction (A : Weigh n δ) (q : ℕ) :=
  (∑ z, A.μ.real (A.fast z q)) / (2:ℝ)^n

/-- At error allowance one, every strategy meets the accuracy constraint. -/
def identify (n q : ℕ) := ⨆ A : Weigh n 1, A.fraction q

def fixedScale (T : ScaleRun n) : Weigh n 1 where
  Tape := Unit
  μ := Measure.dirac ()
  run _ := T
  halts _ _ := MeasurableSet.of_discrete
  correct _ := MeasurableSet.of_discrete
  good _ := by rw [sub_self]; exact measureReal_nonneg

lemma no_more (q n : ℕ) : identify n q ≤ (cap n q : ℝ)/2^n := by
  letI : Nonempty (Weigh n 1) :=
    ⟨fixedScale (trialScale (q := 0) Fin.elim0 (fun _ => zeroBits n))⟩
  exact ciSup_le fun A => div_le_div_of_nonneg_right (A.sum_fast _) (by positivity)

lemma count_subset (T : Static n) (hq : T.count+1 ≤ q) :
    (T.successes.card:ℝ)/2^n ≤ identify n q := by
  let enc := fun z => List.ofFn fun j => coinSum (panels T j) z
  have inj : ∀ x y, enc x = enc y → T.output x = T.output y := by
    intro x y he
    have e := List.ofFn_injective he
    have h₀ : coinSum (fun _ => true) x = coinSum (fun _ => true) y := by
      simpa [panels] using congrFun e 0
    refine output_unique T fun i => ?_
    have h₁ : coinSum (T.rows i) x = coinSum (T.rows i) y := by
      simpa [panels] using congrFun e i.succ
    rw [as_mass,as_mass,h₀,h₁]
  let D := trialScale (panels T) (T.output ∘ Function.invFun enc)
  let A := fixedScale D
  apply le_trans _ (le_ciSup (f := fun W : Weigh n 1 => W.fraction q)
    (show BddAbove _ from ⟨(cap n q:ℝ)/2^n,Set.forall_mem_range.mpr
      fun W => div_le_div_of_nonneg_right (W.sum_fast _) (by positivity)⟩) A)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (T.successes.card : ℝ) = ∑ _ ∈ T.successes, (1:ℝ) by simp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T.successes)
    (fun _ _ _ => measureReal_nonneg))
  apply sum_le_sum
  intro z hz
  have eq := Function.invFun_eq (f := enc) (show ∃ y, enc y = enc z from ⟨z,rfl⟩)
  have good : D.guess z = z := (inj _ _ eq).trans (mem_filter.mp hz).2
  have he : A.fast z q = Set.univ := Set.eq_univ_of_forall fun _ =>
    ⟨⟨ENNReal.natCast_ne_top _,good⟩,Nat.cast_le.mpr hq⟩
  rw [he,measureReal_univ_eq_one]

theorem identification_exponent (hc : 0 < c) (hc' : c < 2) :
    (∀ᶠ n in atTop, 0 < identify n (horizon c n)) ∧
    Tendsto (powerRate identify c) atTop (𝓝 (-1+c/2)) := by
  exact prefix_exponent identify (fun n q => no_more q n) (fun T h => count_subset T h) hc hc'

end OneMax.Local
