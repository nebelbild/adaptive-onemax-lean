import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integer L1 ball embeds in signs times a multiset with one slack symbol. -/

namespace OneMax

variable {q B : ℕ}

def weight (c : Fin q → ℤ) : ℕ := ∑ i, (c i).natAbs

abbrev Ball (q B : ℕ) := {c : Fin q → ℤ // weight c ≤ B}

private def bars (x : Ball q B) : Sym (Option (Fin q)) B :=
  ⟨(∑ i : Fin q, Multiset.replicate (x.val i).natAbs (some i)) +
    Multiset.replicate (B - weight x.val) none, by
    simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
    exact Nat.add_sub_of_le x.property⟩

private lemma bars_count (x : Ball q B) (i : Fin q) :
    (bars x).val.count (some i) = (x.val i).natAbs := by
  simp [bars, Multiset.count_sum', Multiset.count_replicate]

def packed (x : Ball q B) : (Fin q → Bool) × Sym (Option (Fin q)) B :=
  (fun i => decide (0 ≤ x.val i), bars x)

theorem packed_injective : Function.Injective (@packed q B) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hs : decide (0 ≤ x.val i) = decide (0 ≤ y.val i) :=
    congrFun (congrArg Prod.fst h) i
  have hm : (x.val i).natAbs = (y.val i).natAbs := by
    rw [← bars_count x, ← bars_count y, show bars x = bars y from congrArg Prod.snd h]
  simp only [decide_eq_decide] at hs
  omega

theorem packed_card (q B : ℕ) :
    Fintype.card ((Fin q → Bool) × Sym (Option (Fin q)) B) =
      2 ^ q * (q + B).choose q := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show q + 1 + B - 1 = q + B by omega, Nat.choose_symm_add]

open Real

theorem choose_exp (N q : ℕ) (hq : 0 < q) :
    (N.choose q : ℝ) ≤ (exp 1 * N / q) ^ q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he := Real.pow_div_factorial_le_exp q hq'.le q
  rw [show (q : ℝ) = q * (1 : ℝ) by ring, Real.exp_nat_mul] at he
  calc
    _ ≤ (N : ℝ) ^ q / (q.factorial : ℝ) := Nat.choose_le_pow_div q N
    _ = ((q : ℝ) ^ q / q.factorial) * (N : ℝ) ^ q / (q : ℝ) ^ q := by
      field_simp
    _ ≤ exp 1 ^ q * (N : ℝ) ^ q / (q : ℝ) ^ q := by
      simp only [mul_one] at he
      gcongr
    _ = _ := by rw [div_pow, mul_pow]

end OneMax
