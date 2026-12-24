import OneMax.Local.Images
import OneMax.Local.Disclosure
import OneMax.Local.Sharp
import OneMax.Local.ErrorLimit
import OneMax.Local.Depth
import OneMax.Local.Decisions
import OneMax.Local.Results
import OneMax.Local.Tour
import OneMax.Online.Results
import OneMax.Online.OneRead
import OneMax.Online.BirthScores
import OneMax.Online.Blind
import OneMax.Online.Stateful
import OneMax.Unbiased.Limit

/-! Local generation, delayed scores and adaptive integer queries in OneMax. -/

noncomputable section
namespace OneMax.Paper

open Real Filter Finset MeasureTheory
open scoped ENNReal Topology

/-- The floor extends the integer answer rule to arbitrary histories. -/
def questions {d : ℕ} (Z : Finset (Fin d → ℝ))
    (v : List ℤ → Fin d → ℝ) (b : List ℤ → ℝ) : Tree Z d where
  row := v
  bias := b
  answer h z := ⌊b h + ∑ j, v h j * z.val j⌋

/-- Lemma 4 bounds the number of answer sequences for targets in a Euclidean ball. -/
theorem answer_sequences {d q : ℕ} (hq : 0 < q) (Z : Finset (Fin d → ℝ))
    (u : Fin d → ℝ) (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (v : List ℤ → Fin d → ℝ) (b : List ℤ → ℝ)
    (ball : ∀ z ∈ Z, (∑ j, (z j - u j)^2) ≤ R^2)
    (node : ∀ (z : Z) i, i < q →
      let h := (questions Z v b).history z i
      (∑ j, v h j ^ 2) ≤ L ∧ ∃ a : ℤ, b h + ∑ j, v h j * z.val j = (a : ℝ)) :
    let m := ((questions Z v b).strings q).card
    let C := 2 ^ q * (q + ⌊R * √((q : ℝ) * L) + q / 2⌋₊).choose q
    m ≤ C ∧ (C : ℝ) ≤ (exp 1 * (3 + 2 * R * √(L / q))) ^ q := by
  refine ⟨(questions Z v b).transcripts hR hL
    (fun z => ball z.val z.property) ?_, transcripts_exp hq hR hL⟩
  intro z i hi
  obtain ⟨hr, a, ha⟩ := node z i hi
  refine ⟨hr, ?_⟩
  let h := (questions Z v b).history z i
  change (↑⌊b h + ∑ j, v h j * z.val j⌋ : ℝ) = b h + ∑ j, v h j * z.val j
  rw [ha, Int.floor_intCast]

attribute [local instance] Algorithm.space Algorithm.prob

/-- Finite-budget hit bound for a uniform target. -/
theorem finite_budget {n : ℕ} (A : Algorithm n) (q : ℕ) :
    (∑ z : Fin n → Bool, A.μ.real {ω | time (A.policy ω) z ≤ q}) / (2 : ℝ)^n ≤
      (2 : ℝ)^q / 2^n * ((q + ⌊((n : ℝ) * √(q : ℝ) + q) / 2⌋₊).choose q : ℝ) := by
  simp only [time_eq]
  exact (asTree A).finite_hit q

/-- Uniform upper bound on the success exponent. -/
theorem uniform_exponent {c : ℝ} (hc : 0 < c) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Algorithm n,
      (∑ z : Fin n → Bool, A.μ.real
        {ω | time (A.policy ω) z ≤ (⌊c * n / (log n / log 2)⌋₊ : ℕ)}) / (2 : ℝ)^n ≤
        (2 : ℝ)^((c/2 - 1 + δ) * n) := by
  filter_upwards [subcritical hc hd] with n h
  intro A
  simp only [time_eq]
  exact h (asTree A)

theorem first_scored_hit_lower :
    (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ =>
      (⨅ A : Algorithm n, ⨆ z : Fin n → Bool, ∫⁻ ω, time (A.policy ω) z ∂A.μ) *
        ENNReal.ofReal ((log n / log 2) / n)) atTop := by
  simp_rw [minimax_eq]
  exact leading_two

/-- Theorem 8. The cost includes the query at the decoded target. -/
theorem first_scored_hit :
    Tendsto (fun n : ℕ =>
      (⨅ A : Algorithm n, ⨆ z : Fin n → Bool, ∫⁻ ω, time (A.policy ω) z ∂A.μ) *
        ENNReal.ofReal ((log n / log 2) / n)) atTop (𝓝 2) := by
  simp_rw [minimax_eq]
  exact Local.full_limit

def probability (n q : ℕ) :=
  ⨆ A : Algorithm n, (∑ z : Fin n → Bool,
    A.μ.real {ω | time (A.policy ω) z ≤ q}) / (2 : ℝ)^n

lemma hitBest_eq (n q : ℕ) : probability n q = Local.hitBest n q := by
  unfold probability Local.hitBest iSup
  simp only [time_eq]
  apply congrArg sSup
  exact Set.ext fun _ => ⟨fun ⟨A,h⟩ => ⟨asTree A,h⟩,fun ⟨A,h⟩ => ⟨asProgram A,h⟩⟩

theorem restricted_lower (classes : ∀ n, Set (Algorithm n)) :
    (2 : ℝ≥0∞) ≤ liminf (fun n : ℕ =>
      (⨅ A : ↥(classes n), ⨆ z : Fin n → Bool, ∫⁻ ω, time (A.val.policy ω) z ∂A.val.μ) *
        ENNReal.ofReal ((log n / log 2) / n)) atTop := by
  apply first_scored_hit_lower.trans
  refine liminf_le_liminf ?_
  refine Eventually.of_forall fun n => mul_le_mul' ?_ le_rfl
  exact le_iInf fun A => iInf_le _ A.val

/-- Theorem 8 for unbiased operators of unrestricted arity. -/
theorem unbiased_hit :
    Tendsto (fun n : ℕ =>
      (⨅ A : {A : Algorithm n // Unbiased.legal A}, ⨆ z : Bits n,
        ∫⁻ ω, time (A.val.policy ω) z ∂A.val.μ) *
          ENNReal.ofReal ((log n / log 2) / n)) atTop (𝓝 2) :=
  Unbiased.leading

/-- Theorem 8 below the threshold, with a uniform target. -/
theorem first_hit_exponent {c : ℝ} (hc : 0 < c) (hc' : c < 2) :
    let p := fun n : ℕ => probability n ⌊c*n/(log n/log 2)⌋₊
    (∀ᶠ n in atTop, 0 < p n) ∧
    Tendsto (fun n => log (p n)/log 2/n) atTop (𝓝 (-1+c/2)) := by
  simp only [hitBest_eq]
  exact Local.sharp hc hc'

end OneMax.Paper
