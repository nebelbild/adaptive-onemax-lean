import OneMax.Unbiased.Kernel

noncomputable section
namespace OneMax.Unbiased
open Paper Local Finset MeasureTheory Filter Real
open scoped Classical ENNReal Topology
variable {n q : ℕ}

attribute [local instance] Algorithm.space Algorithm.prob

def value (n : ℕ) :=
  ⨅ A : {A : Algorithm n // legal A}, ⨆ z : Bits n,
    ∫⁻ ω, time (A.val.policy ω) z ∂A.val.μ

def plan (X : Fin q → Bits n) (s : List ℤ) :=
  if t : s.length < q then X ⟨s.length,t⟩ else Function.invFun (responses X) s

lemma paid (X : Fin q → Bits n) (ok : Function.Injective (responses X))
    (e : Frame n) (z : Bits n) :
    time ((rotated (plan X)).policy e) z ≤ ((q+1:ℕ):ℝ≥0∞) := by
  let g : List ℤ → Bits n := fun h => e.val (Function.invFun (responses X) h)
  have action : (rotated (plan X)).policy e = withGuess (e.val ∘ X) g := by
    funext s
    simp only [rotated,plan,withGuess]
    split <;> rfl
  rw [action,time_eq,firstHit_le]
  apply reaches
  have eq : responses (e.val ∘ X) z = responses X (e.val.symm z) := by
    unfold responses
    congr 1
    funext i
    simpa using e.property (X i) (e.val.symm z)
  rw [eq]
  unfold g
  rw [Function.leftInverse_invFun ok,Equiv.apply_symm_apply]

theorem achieved (X : Fin q → Bits n) (ok : Function.Injective (responses X)) :
    value n ≤ ((q+1:ℕ):ℝ≥0∞) := by
  let A := rotated (plan X)
  apply iInf_le_of_le (⟨A,admissible _⟩ : {A : Algorithm n // legal A})
  apply iSup_le
  intro z
  change (∫⁻ ω, time (A.policy ω) z ∂A.μ) ≤ _
  calc
    _ ≤ ∫⁻ _ : A.Tape, ((q+1:ℕ):ℝ≥0∞) ∂A.μ := lintegral_mono fun e => paid X ok e z
    _ = _ := by simp

lemma ceiling {c : ℝ} (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, value n ≤ (horizon c n : ℝ≥0∞) := by
  filter_upwards [prefix_plan zero_lt_one (by simpa : 2*(1:ℝ)<c) le_rfl] with n hn
  obtain ⟨T,ht,hs⟩ := hn
  simp only [one_mul,Nat.floor_natCast] at hs
  have hu := eq_univ_of_card T.successes ((card_le_univ _).antisymm ((bits_card n).le.trans hs))
  have yes (z : Bits n) : T.output z = z :=
    (mem_filter.mp (show z ∈ T.successes by simp [hu])).2
  refine (achieved T.rows ?_).trans (by exact_mod_cast ht)
  intro x y eq
  exact (yes x).symm.trans ((output_unique T (congrFun (List.ofFn_injective eq))).trans (yes y))

theorem leading :
    Tendsto (fun n : ℕ => value n * ENNReal.ofReal (binaryLog n / n)) atTop (𝓝 2) := by
  have lo : (2:ℝ≥0∞) ≤ liminf
      (fun n : ℕ => value n * ENNReal.ofReal (binaryLog n / n)) atTop := by
    apply leading_two.trans
    refine liminf_le_liminf ?_
    refine Eventually.of_forall fun n => mul_le_mul' ?_ le_rfl
    rw [← minimax_eq]
    exact le_iInf fun A => iInf_le _ A.val
  apply tendsto_of_le_liminf_of_limsup_le lo
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  have hfin := ne_top_of_lt hx'
  have hx2 : (2:ℝ) < x.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0:ℝ) ≤ 2) hfin).mp
      (by norm_num; exact hx)
  obtain ⟨c,hc,hc'⟩ := exists_between hx2
  have lim := (horizon_rate c (by linarith)).div_const (log 2)
  rw [mul_div_cancel_right₀ _ ln2.ne'] at lim
  apply hx'.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [lim.eventually_lt_const hc',
    ceiling hc,eventually_gt_atTop 1] with n hv hh hn
  apply (mul_le_mul' hh le_rfl).trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_iff_le_toReal hfin]
  unfold binaryLog
  exact le_of_eq_of_le (by ring) hv.le

end OneMax.Unbiased
