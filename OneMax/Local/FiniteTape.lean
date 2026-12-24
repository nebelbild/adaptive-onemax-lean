import OneMax.Local.Pay
noncomputable section
namespace OneMax.Local
open Finset MeasureTheory
open scoped Classical ENNReal

variable {n q j : ℕ} {B : Caps}

def Runs.pad (A : Runs n B q) (h : q ≤ j) : Runs n B j where
  Ω := A.Ω
  space := A.space
  μ := A.μ
  prob := A.prob
  success := A.success
  meas := A.meas
  trace w := pad_replay (A.trace w) h

/-- Average the tape-dependent success sets over a common uniform finite tape. -/
theorem finite_tape {Ω : Type} [Fintype Ω] [Nonempty Ω] (s : Ω → Finset (Bits n))
    (trace : ∀ w, Nonempty (Replay (s w) q 1 (B.M n) (B.H n))) :
    ∃ A : Runs n B q, A.rate = avg (fun z => avg (fun w => flag (z ∈ s w))) := by
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    constructor
    rw [← coe_univ,Measure.smul_apply,Measure.count_apply_finset,card_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
  let A : Runs n B q := ⟨Ω,μ,s,fun _ => trivial,trace⟩
  refine ⟨A,?_⟩
  unfold Runs.rate
  rw [avg,bits_card,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro z _
  change μ.real {w | z ∈ s w} = _
  let W := univ.filter (fun w => z ∈ s w)
  have hw : {w | z ∈ s w} = (W : Set Ω) := by ext; simp [W]
  rw [measureReal_def,hw,Measure.smul_apply,Measure.count_apply_finset,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rw [avg,div_eq_inv_mul]
  have he (w) : flag (z ∈ s w) = if z ∈ s w then (1:ℝ) else 0 := by
    by_cases h : z ∈ s w <;> simp [flag,h]
  simp_rw [he]
  rw [sum_boole]

theorem fixed_tape {S : Finset (Bits n)} (t : Nonempty (Replay S q 1 (B.M n) (B.H n))) :
    ∃ A : Runs n B q, A.rate = (S.card:ℝ)/2^n := by
  obtain ⟨A,h⟩ := finite_tape (B := B) (fun _ : Unit => S) (fun _ => t)
  refine ⟨A,h.trans ?_⟩
  simp only [avg, bits_card,Nat.cast_pow,Nat.cast_ofNat,flag]
  simp

end OneMax.Local
