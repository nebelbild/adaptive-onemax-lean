import OneMax.Local.Birth
import OneMax.Randomized

noncomputable section
namespace OneMax.Local
open Finset Real MeasureTheory
open scoped Classical ENNReal

variable {n q r M H : ℕ}

def originScore (z : Bits n) : Fin (n+1) :=
  ⟨(univ.filter fun i => zeroBits n i = z i).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp))⟩

lemma origin_eq (z : Bits n) : score (zeroBits n) z = (originScore z).val := by
  simp [score, sum_boole, originScore]

/-- A replay certificate records the outputs and paid queries on successful runs. The
label is constant for return and gives the first hit index for hit. -/
structure Replay (S : Finset (Bits n)) (q r M H : ℕ) where
  label : S → Fin H
  paid : S → Fin q → Bits n
  saved : ∀ x, Archive (paid x) r M
  next : ∀ x y, label x = label y → ∀ i,
    Prior (fun t j => score (paid t j) t.val) x y i → paid x i = paid y i
  answer : Fin H → (Fin q → ℤ) → Bits n
  correct : ∀ x, answer (label x) (fun j => score (paid x j) x.val) = x.val

theorem per_tape (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    {S : Finset (Bits n)} (A : Replay S q r M H) :
    (S.card : ℝ) ≤ ((n:ℝ)+1) * H * factor n q r M := by
  let f (x : S) := (originScore x.val, A.label x)
  let I := Fin (n+1) × Fin H
  have part (i : I) : (Fintype.card {x : S // f x = i} : ℝ) ≤ factor n q r M := by
    have eq (x y : {x : S // f x = i}) := x.property.trans y.property.symm
    apply birth hn hq hr (fun x : {x : S // f x = i} => x.val.val)
      (fun x => A.paid x.val) (fun x => A.saved x.val)
    · intro x y
      rw [origin_eq, origin_eq]
      exact congrArg (fun v : Fin (n+1) => (v.val : ℤ)) (congrArg Prod.fst (eq x y))
    · intro x y
      exact A.next x.val y.val (congrArg Prod.snd (eq x y))
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      have el : A.label x.val = A.label y.val := congrArg Prod.snd (eq x y)
      have e := A.correct x.val
      rw [el, funext h, A.correct y.val] at e
      exact e.symm
  have ht := sum_le_sum (s := univ) (fun i _ => part i)
  rw [← Nat.cast_sum, ← Fintype.card_sigma, Fintype.card_congr
    (Equiv.sigmaFiberEquiv f), Fintype.card_coe] at ht
  simpa [I, mul_assoc] using ht

def upper (n q r M H : ℕ) : ℝ := ((n:ℝ)+1) * H / 2^n * factor n q r M

/-- Average the transcript bound over the private tape. -/
theorem local_bound (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (wins : Ω → Finset (Bits n)) (meas : ∀ z, MeasurableSet {w | z ∈ wins w})
    (A : ∀ w, Replay (wins w) q r M H) :
    (∑ z, μ.real {w | z ∈ wins w}) / (2:ℝ)^n ≤ upper n q r M H := by
  let c := ((n:ℝ)+1)*H*factor n q r M
  let f := fun z => Set.indicator {w | z ∈ wins w} (1 : Ω → ℝ≥0∞)
  have hf (z : Bits n) : Measurable (f z) := measurable_const.indicator (meas z)
  have pt (w : Ω) : (∑ z, f z w) ≤ ENNReal.ofReal c := by
    simp only [f, Set.indicator, Set.mem_setOf_eq, Pi.one_apply, sum_boole,
      filter_mem_eq_inter, univ_inter]
    simpa using ENNReal.ofReal_le_ofReal (per_tape hn hq hr (A w))
  have bound : (∑ z, μ {w | z ∈ wins w}) ≤ ENNReal.ofReal c := by
    calc
      _ = ∑ z, ∫⁻ w, f z w ∂μ :=
        sum_congr rfl fun z _ => (lintegral_indicator_one (meas z)).symm
      _ = ∫⁻ w, ∑ z, f z w ∂μ := (lintegral_finset_sum _ (fun z _ => hf z)).symm
      _ ≤ ∫⁻ _w, ENNReal.ofReal c ∂μ := lintegral_mono pt
      _ = _ := by simp
  have hc : 0 ≤ c := by unfold c factor; positivity
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ENNReal.toReal_ofReal hc] at h
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^n)).trans
  exact le_of_eq (by unfold c upper; ring)

end OneMax.Local
