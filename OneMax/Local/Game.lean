import OneMax.Local.Baseline

/-! The local game pairs a bound on successful paths with guarantees from three
feasible strategies. -/

noncomputable section
namespace OneMax.Local
open Finset Real MeasureTheory
open scoped Classical
variable {n q : ℕ} {B : Caps}

/-- The replay uses earlier answers in payment order. A hit label specifies the
stopping birth, while return uses one constant label. -/
structure Evidence (B : Caps) (q : ℕ) (S : Finset (Bits n)) where
  label : S → Fin (B.H n)
  paid : S → Fin q → Bits n
  run : ∀ z, Path z.val B (paid z)
  prior : ∀ x y, label x = label y → ∀ i,
    Prior (fun t j => score (paid t j) t.val) x y i → paid x i = paid y i
  point : Fin (B.H n) → (Fin q → ℤ) → Bits n
  success : ∀ x, point (label x) (fun j => score (paid x j) x.val) = x.val

def Evidence.replay {S : Finset (Bits n)} (A : Evidence B q S) :
    Replay S q 1 (B.M n) (B.H n) :=
  ⟨A.label,A.paid,fun z => (A.run z).archive,A.prior,A.point,A.success⟩

structure Runs (n : ℕ) (B : Caps) (q : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  success : Ω → Finset (Bits n)
  meas : ∀ z, MeasurableSet {w | z ∈ success w}
  trace : ∀ w, Nonempty (Replay (success w) q 1 (B.M n) (B.H n))

attribute [local instance] Runs.space Runs.prob
def Runs.rate (A : Runs n B q) :=
  (∑ z, A.μ.real {w | z ∈ A.success w}) / (2:ℝ)^n

lemma Runs.unit (A : Runs n B q) : A.rate ≤ 1 := by
  unfold rate
  apply (div_le_iff₀ (by positivity)).mpr
  have h := sum_le_sum (s := univ) (fun z : Bits n => fun _ =>
    measureReal_le_one (μ := A.μ) (s := {w | z ∈ A.success w}))
  simpa [Bits] using h

inductive Rule | chosen | uniform deriving DecidableEq

def baseline (r : Rule) (n : ℕ) (B : Caps) : ℝ :=
  match r with
  | .chosen => 1
  | .uniform => avg (fun v : Sites n B.B => flag (covers v))

def Static.fits (T : Static n) (B : Caps) (q : ℕ) : Prop :=
  T.count ≤ q ∧ T.moves ≤ B.B ∧ T.moves ≤ B.P ∧ T.moves ≤ B.w

def Plan.fits (P : Plan n) (B : Caps) (q : ℕ) : Prop :=
  P.queries ≤ q ∧ P.calls ≤ B.B ∧ P.changes ≤ B.P ∧ P.changes ≤ B.w

/-- Feasible values are lower bounds on success probability. A certificate may count
a subset of a strategy's successes. -/
structure Game (n : ℕ) (r : Rule) (B : Caps) where
  feasible : ℕ → Set ℝ
  zero : ∀ q, 0 ∈ feasible q
  more : Monotone feasible
  paths : ∀ q, 0 < q → ∀ p ∈ feasible q, ∃ A : Runs n B q, p ≤ A.rate
  sweep : 0 < n → B.allows n → baseline r n B ∈ feasible n
  masks : r = .chosen → ∀ q (T : Static n), T.fits B q →
    (T.successes.card:ℝ)/2^n ∈ feasible q
  batches : r = .uniform → ∀ q (P : Plan n), P.fits B q → P.probability ∈ feasible q

namespace Game
variable {r : Rule} (G : Game n r B)

def V (q : ℕ) := sSup (G.feasible q)

lemma one (q : ℕ) : ∀ p ∈ G.feasible q, p ≤ 1 := by
  intro p hp
  obtain ⟨A,ha⟩ := G.paths (q+1) (by omega) p (G.more (Nat.le_succ q) hp)
  exact ha.trans A.unit

lemma achieves {p : ℝ} (h : p ∈ G.feasible q) : p ≤ G.V q :=
  le_csSup ⟨1,G.one q⟩ h

lemma mono : Monotone G.V :=
  fun i _ h => csSup_le ⟨0,G.zero i⟩ fun _ hp => G.achieves (G.more h hp)

lemma bounded (q) : G.V q ≤ 1 := csSup_le ⟨0,G.zero q⟩ (G.one q)

theorem ceiling (hn : 0 < n) (hq : 0 < q) :
    G.V q ≤ upper n q 1 (B.M n) (B.H n) := by
  apply csSup_le ⟨0,G.zero q⟩
  intro p hp
  obtain ⟨A,ha⟩ := G.paths q hq p hp
  exact ha.trans (local_bound hn hq (by decide) A.μ A.success A.meas fun w => Classical.choice (A.trace w))

def meets (δ : ℝ) (q : ℕ) := q ≤ B.B ∧ G.V B.B - δ ≤ G.V q
def star (δ : ℝ) := sInf {q | G.meets δ q}

theorem least {δ : ℝ} (hd : 0 ≤ δ) : IsLeast {q | G.meets δ q} (G.star δ) :=
  ⟨Nat.sInf_mem ⟨B.B, le_rfl, sub_le_self _ hd⟩, fun _ h => Nat.sInf_le h⟩

end Game
end OneMax.Local
