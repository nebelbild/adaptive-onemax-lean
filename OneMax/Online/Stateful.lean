import OneMax.Online.Memory
import OneMax.Online.Value

noncomputable section
namespace OneMax.Local.Online
open MeasureTheory
open scoped Classical
variable {n q : ℕ} {r : Rule} {B : Caps}

/-- The private tape supplies the initial controller state. -/
structure Controller (n : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  M : Type
  initial : Ω → M
  step : M → Command n M

attribute [local instance] Controller.space Controller.prob Mixed.space Mixed.prob

def Controller.eval (C : Controller n) (r : Rule) (B : Caps) (q : ℕ) (ω : C.Ω) :=
  run r B q (expand C.step (B.B+B.P+q) (C.initial ω))

theorem Controller.unroll (C : Controller n) (ω : C.Ω) (z : Bits n) (v : Sites n B.B)
    (k : ℕ) (hk : B.B+B.P+q ≤ k) :
    C.eval r B q ω z v = run r B q (expand C.step k (C.initial ω)) z v :=
  stable _ _ _ _ _ _ _ le_rfl hk

def Controller.valid (C : Controller n) (r : Rule) (B : Caps) (q : ℕ) :=
  (∀ ω z v, C.eval r B q ω z v ≠ none) ∧
    ∀ z v, MeasurableSet {ω | C.eval r B q ω z v = some true}

def Controller.probability (C : Controller n) (r : Rule) (B : Caps) (q : ℕ) :=
  ∫ ω, rate (fun z v => C.eval r B q ω z v = some true) ∂C.μ

def Controller.programs (C : Controller n) (ok : C.valid r B q) : Mixed n r B q :=
  ⟨C.Ω,C.μ,fun ω => expand C.step (B.B+B.P+q) (C.initial ω),ok.1,ok.2⟩

def Mixed.controller (A : Mixed n r B q) : Controller n :=
  ⟨A.Ω,A.μ,Program n,A.choose,inspect⟩

/-- Pointwise agreement for each private tape, target and site sequence. -/
theorem Mixed.realize (A : Mixed n r B q) (ω : A.Ω) :
    A.controller.eval r B q ω = run r B q (A.choose ω) := by
  funext z v
  exact rebuild _ z v _ _ le_rfl

/-- Controllers and mixtures of decision trees attain the same set of success
probabilities at every finite budget. -/
theorem stateful_rates :
    {p | ∃ C : Controller n, C.valid r B q ∧ C.probability r B q = p} =
      Set.range (Mixed.probability (n := n) (r := r) (B := B) (q := q)) := by
  ext p
  constructor
  · rintro ⟨C,ok,rfl⟩
    exact ⟨C.programs ok,rfl⟩
  rintro ⟨A,rfl⟩
  have e : A.controller.eval r B q =
      fun ω => run r B q (A.choose ω) := funext A.realize
  refine ⟨A.controller,?_,?_⟩
  · unfold Controller.valid
    rw [e]
    exact ⟨A.valid,A.events⟩
  unfold Controller.probability
  rw [e]
  rfl

theorem stateful_value :
    sSup {p | ∃ C : Controller n, C.valid r B q ∧ C.probability r B q = p} =
      V n r B q := by rw [stateful_rates,V]

end OneMax.Local.Online
