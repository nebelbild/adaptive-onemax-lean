import OneMax.Limit

/-! Relating the stopping policy to its padded transcript tree.
A hit at index `i` costs `i + 1` queries. -/

noncomputable section
namespace OneMax.Paper

open Finset MeasureTheory Filter
open scoped Classical ENNReal

variable {n : ℕ}

def exactScore (x z : Fin n → Bool) : ℤ :=
  (n : ℤ) - (univ.filter fun j => x j ≠ z j).card

def play (A : List ℤ → Option (Fin n → Bool)) (z : Fin n → Bool) : ℕ → Option (List ℤ)
  | 0 => some []
  | i+1 => do
    let h ← play A z i
    let x ← A h
    return h ++ [exactScore x z]

def query (A : Policy n) (z : Bits n) (i : ℕ) := (play A z i).bind A

def time (A : Policy n) (z : Bits n) : ℝ≥0∞ :=
  if h : ∃ i, query A z i = some z then ((Nat.find h + 1 : ℕ) : ℝ≥0∞) else ⊤

lemma score_eq (x z : Bits n) : exactScore x z = score x z := by
  have hn : (n : ℤ) = ∑ _j : Fin n, (1 : ℤ) := by simp
  unfold exactScore score
  rw [hn, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : x j = z j <;> simp [e]

private def live (A : Policy n) (h : List ℤ) : Prop :=
  ∀ i : Fin h.length, (A (h.take i.val)).isSome

private theorem live_next (A : Policy n) (h : List ℤ) (a : ℤ) :
    live A (h ++ [a]) ↔ live A h ∧ (A h).isSome := by
  constructor
  · intro hall
    constructor
    · intro j
      have v := hall ⟨j.val, by simp; omega⟩
      simpa only [List.take_append_of_le_length j.isLt.le] using v
    · simpa using hall ⟨h.length, by simp⟩
  · rintro ⟨h0, h1⟩ i
    have hi := i.isLt
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | e
    · simpa [e] using h1
    · rw [List.take_append_of_le_length e.le]
      exact h0 ⟨i.val, e⟩

private theorem play_eq (A : Policy n) (z : Bits n) (i : ℕ) :
    play A z i = if live A ((oracle A).history z i)
      then some ((oracle A).history z i) else none := by
  induction i with
  | zero => simp [play, Tree.history, live]
  | succ i ih =>
    rw [play, ih, Tree.history]
    generalize (oracle A).history z i = h
    by_cases hl : live A h
    · cases ha : A h with
      | none => simp [hl, ha, live_next]
      | some x =>
        have hx : ask A h = some x := (if_pos hl).trans ha
        have hy : (oracle A).answer h z = exactScore x z := by simp [oracle, hx, score_eq]
        simp [hl, ha, live_next, hy]
    · simp [hl, live_next]

/-- The active steps of the padded tree coincide with the queries of the stopping
policy. -/
theorem query_eq (A : Policy n) (z : Bits n) (i : ℕ) :
    query A z i = ask A ((oracle A).history z i) := by
  rw [query, play_eq, ask, live]
  split <;> simp_all

theorem time_eq (A : Policy n) (z : Bits n) : time A z = firstHit A z := by
  unfold time
  split
  · rename_i h
    apply le_antisymm
    · apply le_iInf
      intro k
      split
      · rename_i hh
        obtain ⟨i, hi, ha⟩ := hh
        have hq : query A z i = some z := (query_eq _ _ _).trans ha
        have le : Nat.find h + 1 ≤ k := Nat.succ_le_of_lt ((Nat.find_min' h hq).trans_lt hi)
        exact_mod_cast le
      · exact le_top
    · apply (firstHit_le _ _ _).mpr
      exact ⟨Nat.find h, Nat.lt_succ_self _, (query_eq _ _ _).symm.trans (Nat.find_spec h)⟩
  · rename_i h
    symm
    apply (never_hit _ _).mpr
    rintro q ⟨i, _, hi⟩
    exact h ⟨i, (query_eq _ _ _).trans hi⟩

/-- Randomized search as a distribution over policies. -/
structure Algorithm (n : ℕ) where
  Tape : Type
  [space : MeasurableSpace Tape]
  μ : Measure Tape
  [prob : IsProbabilityMeasure μ]
  policy : Tape → List ℤ → Option (Fin n → Bool)
  events : ∀ (z : Fin n → Bool) (q : ℕ),
    MeasurableSet {ω | time (policy ω) z ≤ q}

attribute [local instance] Algorithm.space Algorithm.prob Randomized.space Randomized.prob

/-- Embed a deterministic policy by taking a constant private tape. -/
def deterministic (A : Policy n) : Algorithm n where
  Tape := Unit
  μ := Measure.dirac ()
  policy _ := A
  events _ _ := MeasurableSet.of_discrete

def asTree (A : Algorithm n) : Randomized n where
  Tape := A.Tape
  μ := A.μ
  run := A.policy
  measurable z q := by simpa only [time_eq, firstHit_le] using A.events z q

def asProgram (A : Randomized n) : Algorithm n where
  Tape := A.Tape
  μ := A.μ
  policy := A.run
  events z q := by simpa only [time_eq, firstHit_le] using A.measurable z q

theorem minimax_eq (n : ℕ) :
    (⨅ A : Algorithm n, ⨆ z : Fin n → Bool, ∫⁻ ω, time (A.policy ω) z ∂A.μ) = complexity n := by
  simp only [time_eq]
  apply le_antisymm
  · apply le_iInf
    intro A
    exact iInf_le_of_le (asProgram A) le_rfl
  · apply le_iInf
    intro A
    exact iInf_le_of_le (asTree A) le_rfl

end OneMax.Paper
