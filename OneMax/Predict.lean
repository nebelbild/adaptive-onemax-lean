import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a private tape and list the answers in chronological order, starting at
position zero. The assumptions apply to reachable prefixes. -/

noncomputable section
namespace OneMax
open Finset

abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {α : Type*}

/-- The oracle evaluates the selected affine query at the hidden target. -/
structure Tree (α : Type*) (d : ℕ) where
  row : List ℤ → Vec d
  bias : List ℤ → ℝ
  answer : List ℤ → α → ℤ

namespace Tree

variable (P : Tree α d)

def history (x : α) : ℕ → List ℤ
  | 0 => []
  | i + 1 => let h := history x i; h ++ [P.answer h x]

def valid (z : α → Vec d) (L : ℝ) (q : ℕ) : Prop :=
  ∀ x i, i < q →
    let h := P.history x i
    (∑ j, P.row h j ^ 2) ≤ L ∧
      (P.answer h x : ℝ) = P.bias h + ∑ j, P.row h j * z x j

def predict (h : List ℤ) (w : Vec d) : ℝ := P.bias h + ∑ j, P.row h j * w j

def step (L : ℝ) (h : List ℤ) (w : Vec d) (a : ℤ) : Vec d :=
  fun j => w j + ((a : ℝ) - P.predict h w) / L * P.row h j

def state (u : Vec d) (L : ℝ) (x : α) : ℕ → Vec d
  | 0 => u
  | i + 1 => let h := P.history x i; P.step L h (state u L x i) (P.answer h x)

def err (u : Vec d) (L : ℝ) (x : α) (i : ℕ) : ℝ :=
  (P.answer (P.history x i) x : ℝ) - P.predict (P.history x i) (P.state u L x i)

/-- One step with the potential scaled by L. At L = 0 every row vanishes. -/
lemma decrease {L : ℝ} (hL : 0 ≤ L) (h : List ℤ) (z w : Vec d) (a : ℤ)
    (hr : (∑ j, P.row h j ^ 2) ≤ L)
    (ha : (a : ℝ) = P.bias h + ∑ j, P.row h j * z j) :
    L * (∑ j, (z j - P.step L h w a j) ^ 2) + ((a : ℝ) - P.predict h w) ^ 2 ≤
      L * ∑ j, (z j - w j) ^ 2 := by
  let e := (a : ℝ) - P.predict h w
  have he : (∑ j, P.row h j * (z j - w j)) = e := by
    simp only [e, predict, ha, mul_sub, sum_sub_distrib]
    ring
  change _ + e ^ 2 ≤ _
  rcases hL.eq_or_lt with hz | hp
  · have zero (j : Fin d) : P.row h j = 0 := by
      have h1 := single_le_sum (f := fun k => P.row h k ^ 2)
        (fun k _ => sq_nonneg _) (mem_univ j)
      nlinarith
    have he0 : e = 0 := by rw [← he]; simp [zero]
    simp [← hz, he0]
  have expand :
      (∑ j, (z j - P.step L h w a j) ^ 2) =
      (∑ j, (z j - w j) ^ 2) - 2 * (e / L) * (∑ j, P.row h j * (z j - w j)) +
        (e / L) ^ 2 * ∑ j, P.row h j ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [step, e]
    ring
  rw [expand, he]
  calc
    _ ≤ L * ((∑ j, (z j - w j) ^ 2) - 2 * (e / L) * e + (e / L) ^ 2 * L) +
        e ^ 2 := by gcongr
    _ = _ := by field_simp; ring

/-- Sum the squared prediction errors along one adaptive path. -/
theorem energy {z : α → Vec d} {u : Vec d} {R L : ℝ} {q : ℕ}
    (hL : 0 ≤ L) (hv : P.valid z L q) (x : α)
    (hx : (∑ j, (z x j - u j) ^ 2) ≤ R ^ 2) :
    (∑ i ∈ range q, P.err u L x i ^ 2) ≤ L * R ^ 2 := by
  have aux (k : ℕ) (hk : k ≤ q) :
      L * (∑ j, (z x j - P.state u L x k j) ^ 2) +
        (∑ i ∈ range k, P.err u L x i ^ 2) ≤ L * R ^ 2 := by
    induction k with
    | zero => simpa [state] using mul_le_mul_of_nonneg_left hx hL
    | succ k ih =>
      obtain ⟨hr, ha⟩ := hv x k hk
      have h := P.decrease hL (P.history x k) (z x) (P.state u L x k)
        (P.answer (P.history x k) x) hr ha
      rw [sum_range_succ, add_comm _ (P.err u L x k ^ 2), ← add_assoc]
      rw [state]
      exact (add_le_add_right h _).trans (ih (by omega))
  exact (le_add_of_nonneg_left (by positivity)).trans (aux q le_rfl)

end Tree
end OneMax
