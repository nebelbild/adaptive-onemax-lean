import OneMax.Local.FiniteTape
import OneMax.Local.Execution
noncomputable section
namespace OneMax.Local
open Finset MeasureTheory Real Filter
open scoped Topology Classical

variable {n q : ℕ} {B : Caps} {r : Rule}

/-- Replay uses payment order. In hit mode the label marks the first visit
to the target. -/
structure Controller (n : ℕ) (B : Caps) (q : ℕ) where
  ask : Fin (B.H n) → (i : Fin q) → (Fin i.val → ℤ) → Bits n
  finish : Fin (B.H n) → (Fin q → ℤ) → Bits n

def earlier (a : Fin q → ℤ) (i : Fin q) : Fin i.val → ℤ :=
  fun j => a ⟨j.val,lt_trans j.isLt i.isLt⟩

/-- Successful runs include unscored parent changes. Hit labels count distinct
points in the order of their first appearance, including the origin. -/
def Controller.wins (C : Controller n B q) (z : Bits n) : Prop :=
  ∃ l a, (∀ i, a i = score (C.ask l i (earlier a i)) z) ∧
    Nonempty (Path z B (fun i => C.ask l i (earlier a i))) ∧ C.finish l a = z

theorem Controller.records (C : Controller n B q) (S : Finset (Bits n))
    (h : ∀ z ∈ S, C.wins z) : Nonempty (Evidence B q S) := by
  choose label a hs hp hout using (fun z : S => show ∃ l a,
    (∀ i, a i = score (C.ask l i (earlier a i)) z.val) ∧
      Nonempty (Path z.val B (fun i => C.ask l i (earlier a i))) ∧
      C.finish l a = z.val from h z.val z.property)
  let X (z : S) (i : Fin q) := C.ask (label z) i (earlier (a z) i)
  refine ⟨⟨label,X,fun z => Classical.choice (hp z),?_,C.finish,?_⟩⟩
  · intro x y he i hi
    have same : earlier (a x) i = earlier (a y) i := by
      funext j
      unfold earlier
      rw [hs,hs y]
      exact hi _ j.isLt
    unfold X
    rw [same,he]
  intro z
  refine Eq.trans ?_ (hout z)
  exact congrArg (C.finish (label z)) (funext (hs z)).symm

/-- A randomized trial assigns a set of successful targets to each tape. -/
structure Trial (n : ℕ) (B : Caps) (q : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  script : Ω → Controller n B q
  success : Ω → Finset (Bits n)
  observed : ∀ w z, z ∈ success w → (script w).wins z
  meas : ∀ z, MeasurableSet {w | z ∈ success w}

attribute [local instance] Trial.space Trial.prob

def Trial.runs (A : Trial n B q) : Runs n B q where
  Ω := A.Ω
  μ := A.μ
  success := A.success
  meas := A.meas
  trace w := ⟨(Classical.choice ((A.script w).records _ (A.observed w))).replay⟩

theorem Trial.ceiling (A : Trial n B q) (hn : 0 < n) (hq : 0 < q) :
    (∑ z, A.μ.real {w | z ∈ A.success w}) / (2:ℝ)^n ≤ upper n q 1 (B.M n) (B.H n) :=
  local_bound hn hq (by decide) A.μ A.success A.meas (fun w => Classical.choice (A.runs.trace w))

/-- The plan's success event implies a correct reply. -/
theorem Plan.guarantee (P : Plan n) :
    P.probability ≤ avg (fun z => avg (fun w => flag (P.reply z w = z))) := by
  apply avg_le
  intro z
  apply avg_le
  intro w
  by_cases h : P.wins z w
  · exact (flag_le _).trans_eq (flag_eq (P.wins_reply z w h)).symm
  rw [flag_no h]
  exact flag_nn _

end OneMax.Local
