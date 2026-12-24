import OneMax.Local.Prefix

noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

def coinSum (x z : Bits n) : ℤ := ∑ i, if x i && z i then 1 else 0

def weighTree (x : List ℤ → Bits n) : Tree (Bits n) n where
  row h := bitsReal (x h)
  bias _ := 0
  answer h := coinSum (x h)

lemma legal_scale (x : List ℤ → Bits n) (q : ℕ) : (weighTree x).valid bitsReal n q := by
  intro z i _
  let h := (weighTree x).history z i
  constructor
  · have bound (j : Fin n) : (bitsReal (x h) j)^2 ≤ 1 := by
      cases he : x h j <;> simp [bitsReal,he]
    exact (sum_le_sum (fun j _ => bound j)).trans (by simp)
  · change (coinSum (x h) z : ℝ) = 0 + ∑ j, bitsReal (x h) j * bitsReal z j
    rw [zero_add,coinSum,Int.cast_sum]
    apply sum_congr rfl
    intro j _
    cases hx : x h j <;> cases hz : z j <;> norm_num [bitsReal,hx,hz]

/-- Padded adaptive weighing tree. The decoder at each horizon decides both
whether to stop and what to output from the answers available then. -/
structure ScaleRun (n : ℕ) where
  x : List ℤ → Bits n
  out : List ℤ → Option (Bits n)
  τ : Bits n → ℝ≥0∞
  discrete : ∀ z, τ z ≠ ⊤ → ∃ k : ℕ, τ z = k
  guess : Bits n → Bits n
  acts : ∀ z (q : ℕ), out ((weighTree x).history z q) =
    if τ z ≤ q then some (guess z) else none

def ScaleRun.wins (T : ScaleRun n) (z : Bits n) := T.τ z ≠ ⊤ ∧ T.guess z = z

lemma by_tape (T : ScaleRun n) (q : ℕ) :
    (univ.filter fun z => T.wins z ∧ T.τ z ≤ q).card ≤ cap n q := by
  rw [cap_eq]
  apply le_trans _ ((weighTree T.x).transcripts (by positivity) (by positivity) radius (legal_scale T.x q))
  apply card_le_card_of_injOn (fun z => (weighTree T.x).history z q)
  · exact fun z _ => mem_image.mpr ⟨z, mem_univ _, rfl⟩
  · intro x hx y hy he
    obtain ⟨⟨_,h1⟩,h2⟩ := (mem_filter.mp hx).2
    obtain ⟨⟨_,h3⟩,h4⟩ := (mem_filter.mp hy).2
    simpa [T.acts,h1,h2,h3,h4] using congrArg T.out he

structure Weigh (n : ℕ) (δ : ℝ) where
  Tape : Type
  [space : MeasurableSpace Tape]
  μ : Measure Tape
  [prob : IsProbabilityMeasure μ]
  run : Tape → ScaleRun n
  halts : ∀ z (q : ℕ), MeasurableSet {ω | (run ω).τ z ≤ q}
  correct : ∀ z, MeasurableSet {ω | (run ω).wins z}
  good : ∀ z, 1-δ ≤ μ.real {ω | (run ω).wins z}

attribute [local instance] Weigh.space Weigh.prob

namespace Weigh
variable (A : Weigh n δ)
def expected (z : Bits n) := ∫⁻ ω, (A.run ω).τ z ∂A.μ
def worst := ⨆ z, A.expected z
def fast (z : Bits n) (q : ℕ) : Set A.Tape := {ω | (A.run ω).wins z ∧ (A.run ω).τ z ≤ q}
lemma fast_meas (z : Bits n) (q : ℕ) : MeasurableSet (A.fast z q) :=
  (A.correct z).inter (A.halts z q)

lemma sum_fast (q : ℕ) : (∑ z, A.μ.real (A.fast z q)) ≤ cap n q := by
  let f := fun z => (A.fast z q).indicator (1 : A.Tape → ℝ≥0∞)
  have hf (z : Bits n) : Measurable (f z) :=
    measurable_const.indicator (A.fast_meas z q)
  have pt (ω : A.Tape) : (∑ z, f z ω) ≤ cap n q := by
    simp only [f, Set.indicator, fast, Set.mem_setOf_eq, Pi.one_apply, sum_boole]
    exact_mod_cast by_tape (A.run ω) q
  have le : (∑ z, A.μ (A.fast z q)) ≤ (cap n q : ℝ≥0∞) := by
    calc
      _ = ∑ z, ∫⁻ ω, f z ω ∂A.μ :=
        sum_congr rfl fun z _ => (lintegral_indicator_one (A.fast_meas z q)).symm
      _ = ∫⁻ ω, ∑ z, f z ω ∂A.μ := (lintegral_finset_sum _ (fun z _ => hf z)).symm
      _ ≤ ∫⁻ _ω, (cap n q : ℝ≥0∞) ∂A.μ := lintegral_mono pt
      _ = _ := by simp
  have conv := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) le
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ENNReal.toReal_natCast] at conv
  exact conv

end Weigh

def coinCost (n : ℕ) (δ : ℝ) := ⨅ A : Weigh n δ, A.worst

end OneMax.Local
