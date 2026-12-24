import OneMax.Predict
import OneMax.Counting

/-! Sequential decoding and the two inequalities of the transcript lemma. -/

noncomputable section
namespace OneMax
open Real Finset

def budget (R L : ℝ) (q : ℕ) := ⌊R * √((q : ℝ) * L) + (q : ℝ) / 2⌋₊

lemma rounded_abs (e : ℝ) : (⌊e + 1/2⌋.natAbs : ℝ) ≤ |e| + 1/2 := by
  rw [Int.cast_natAbs, Int.cast_abs, abs_le]
  constructor <;> linarith [Int.floor_le (e + 1/2), Int.lt_floor_add_one (e + 1/2),
    le_abs_self e, neg_le_abs e]

lemma rounded_weight {R L : ℝ} {q : ℕ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (e : ℕ → ℝ) (he : (∑ i ∈ range q, e i ^ 2) ≤ L * R ^ 2) :
    weight (fun i : Fin q => ⌊e i.val + 1/2⌋) ≤ budget R L q := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (range q) (fun _ => 1) (fun i => |e i|)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sq_abs] at cs
  apply Nat.le_floor
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun i => ⌊e i + 1/2⌋.natAbs), Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ range q, (|e i| + 1/2) := sum_le_sum fun i _ => rounded_abs _
    _ = (∑ i ∈ range q, |e i|) + (q : ℝ) / 2 := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ √(q : ℝ) * √(L * R ^ 2) + q / 2 := by
      gcongr
      exact cs.trans (by gcongr)
    _ = _ := by rw [Real.sqrt_mul hL, Real.sqrt_sq hR, Real.sqrt_mul (Nat.cast_nonneg q)]; ring

namespace Tree
variable {α : Type*} {d : ℕ} (P : Tree α d) (u : Vec d) (L : ℝ)

def code (x : α) (q : ℕ) : Fin q → ℤ :=
  fun i => ⌊P.err u L x i.val + 1/2⌋

/-- The decoder reads the first q digits in sequence, reconstructing each answer from
the code and the preceding state. -/
def decode {q : ℕ} (c : Fin q → ℤ) : ℕ → List ℤ × Vec d
  | 0 => ([], u)
  | i + 1 =>
    let prev := decode c i
    let a := (if hi : i < q then c ⟨i, hi⟩ else 0) - ⌊1/2 - P.predict prev.1 prev.2⌋
    (prev.1 ++ [a], P.step L prev.1 prev.2 a)

/-- Recover the chronological answers and the predictor state together. -/
theorem recover (x : α) {q k : ℕ} (hk : k ≤ q) :
    P.decode u L (P.code u L x q) k = (P.history x k, P.state u L x k) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    have h : i < q := hk
    have round (a : ℤ) (b : ℝ) : ⌊(a : ℝ) - b + 1/2⌋ - ⌊1/2 - b⌋ = a := by
      rw [show (a : ℝ) - b + 1/2 = a + (1/2 - b) by ring,
        Int.floor_intCast_add, add_sub_cancel_right]
    simp only [decode, ih (by omega), dif_pos h, code, err, round, history, state]

theorem same_code {x y : α} {q : ℕ} (h : P.code u L x q = P.code u L y q) :
    P.history x q = P.history y q := by
  have eq := congrArg (fun c => (P.decode u L c q).1) h
  simpa only [P.recover u L _ (le_refl q)] using eq

def strings [Fintype α] (q : ℕ) := univ.image fun x => P.history x q

theorem empty_string [Fintype α] [Nonempty α] : P.strings 0 = {[]} := by
  ext a
  simp [strings, history, eq_comm]

variable {u L}

/-- Count distinct answer strings via the integer code. -/
theorem transcripts [Fintype α] {R : ℝ} {q : ℕ} {z : α → Vec d}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hx : ∀ x, (∑ j, (z x j - u j) ^ 2) ≤ R ^ 2)
    (hv : P.valid z L q) :
    (P.strings q).card ≤ 2 ^ q * (q + budget R L q).choose q := by
  classical
  letI := Fintype.ofInjective (@packed q (budget R L q)) packed_injective
  let f := fun x : Ball q (budget R L q) => (P.decode u L x.val q).1
  calc
    _ ≤ (univ.image f).card := by
      apply card_le_card
      intro a ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      have hb : weight (P.code u L x q) ≤ budget R L q :=
        rounded_weight hR hL _ (P.energy hL hv x (hx x))
      exact mem_image.mpr ⟨⟨_, hb⟩, mem_univ _, congrArg Prod.fst (P.recover u L x (le_refl q))⟩
    _ ≤ Fintype.card (Ball q (budget R L q)) := card_image_le.trans_eq card_univ
    _ ≤ _ := (Fintype.card_le_of_injective packed packed_injective).trans_eq (packed_card _ _)

end Tree

theorem transcripts_exp {q : ℕ} (hq : 0 < q) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    (↑(2 ^ q * (q + budget R L q).choose q : ℕ) : ℝ) ≤
      (exp 1 * (3 + 2 * R * √(L / q))) ^ q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq := Real.sq_sqrt hq'.le
  have hs : 0 < √(q : ℝ) := by positivity
  have hb : (budget R L q : ℝ) ≤ R * √((q : ℝ) * L) + (q : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  push_cast
  calc
    _ ≤ 2 ^ q * (exp 1 * ((q : ℝ) + budget R L q) / q) ^ q := by
      have hh := choose_exp (q + budget R L q) q hq
      push_cast at hh
      gcongr
    _ ≤ 2 ^ q * (exp 1 * ((q : ℝ) + (R * √((q : ℝ) * L) + q / 2)) / q) ^ q := by
      gcongr
    _ = _ := by
      rw [← mul_pow, Real.sqrt_div hL, Real.sqrt_mul hq'.le]
      congr 1
      field_simp
      linear_combination 2 * R * √L * hsq

end OneMax
