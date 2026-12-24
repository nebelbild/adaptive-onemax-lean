import OneMax.Local.Coins
import OneMax.Local.Visits

noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical
variable {n l j : ℕ}

abbrev Batch (n l : ℕ) := Sites n l × Bits n
abbrev Tape (n l j : ℕ) := Fin j → Batch n l

def step (x : Bits n) (w : Batch n l) := reset (seen w.1) x w.2

theorem pair_bound [NeZero n] (x z y : Bits n) (hl : l ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (gap : 16*(n:ℝ) ≤ p^2 * dist z y * (l+1 : ℝ)) :
    avg (fun w : Batch n l => flag (score (step x w) z = score (step x w) y)) ≤ p := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [avg_prod]
  let f (v : Sites n l) := avg (fun u => flag (ties x z y (seen v) u))
  let S := diff z y
  apply le_of_sq_le_sq _ hp
  apply (avg_sq f).trans
  have h : avg (fun v => (f v)^2) ≤ avg (fun v : Sites n l => 2*invHits S (seen v)) :=
    avg_le (fun v => (coin_collision x z y (seen v)).trans_eq
      (by unfold invHits S; ring))
  rw [avg_scale] at h
  apply h.trans
  rw [dist_card] at gap
  have hs : (0:ℝ) < S.card := by
    by_contra! he
    have eq := le_antisymm he (Nat.cast_nonneg _)
    unfold S at eq
    rw [eq] at gap; linarith
  have hi := inverse_avg S hl
  change 16*(n:ℝ) ≤ p^2 * S.card * ((l:ℝ)+1) at gap
  field_simp at hi
  apply le_of_mul_le_mul_right _ (show 0 < (S.card:ℝ)*(l+1:ℝ) by positivity)
  linarith

def readings (z : Bits n) : {j : ℕ} → Bits n → Tape n l j → Fin j → ℤ
  | 0, _, _ => Fin.elim0
  | _+1, x, w =>
    let p := step x (w 0)
    Fin.cons (score p z) (readings z p (fun i => w i.succ))

theorem chain [NeZero n] (z y : Bits n) (hl : l ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (gap : 16*(n:ℝ) ≤ p^2 * dist z y * (l+1 : ℝ)) (x : Bits n) :
    avg (fun w : Tape n l j => flag (readings z x w = readings y x w)) ≤ p^j := by
  induction j generalizing x with
  | zero => exact avg_bound fun _ => (flag_le _).trans_eq (pow_zero _).symm
  | succ j ih =>
    rw [avg_cons, pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pair_bound x z y hl hp gap) (pow_nonneg hp j))
    rw [← avg_scale]
    apply avg_le
    intro w
    by_cases h : score (step x w) z = score (step x w) y
    · rw [flag_eq h,mul_one]
      apply le_trans _ (ih (step x w))
      apply avg_le
      intro v
      simp only [readings, Fin.cons_succ, Fin.cons_zero, h]
      simp
    rw [flag_no h,mul_zero]
    apply avg_bound
    intro v
    apply (flag_no _).le
    intro e
    exact h (by simpa only [readings,Fin.cons_zero] using congrFun e 0)

def bad (C : Finset (Bits n)) (s : ℕ) (z : Bits n) (w : Tape n l j) : Prop :=
  ∃ y ∈ C, s ≤ dist z y ∧ readings z (zeroBits n) w = readings y (zeroBits n) w

theorem far [NeZero n] (C : Finset (Bits n)) (s : ℕ) (z : Bits n)
    (hl : l ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (gap : 16*(n:ℝ) ≤ p^2 * s * (l+1 : ℝ)) :
    avg (fun w : Tape n l j => flag (bad C s z w)) ≤ C.card*p^j := by
  apply (union_bound C (fun y (w : Tape n l j) => s ≤ dist z y ∧
    readings z (zeroBits n) w = readings y (zeroBits n) w)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  by_cases hy : s ≤ dist z y
  · simp only [hy,true_and]
    exact chain z y hl hp (gap.trans (by gcongr)) _
  exact avg_bound fun _ => (flag_no (fun h => hy h.1)).le.trans (by positivity)

end OneMax.Local
