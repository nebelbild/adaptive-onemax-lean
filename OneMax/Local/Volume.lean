import Mathlib.Data.Fin.Tuple.Sort
import OneMax.Local.Residual
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.MeanInequalities

noncomputable section
namespace OneMax.Local

open Finset Submodule Matrix
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [LinearOrder ι] [Fintype ι]

def gram (X : ι → E) : Matrix ι ι ℝ := Matrix.of fun i j => ⟪X i, X j⟫

omit [Fintype ι] in
lemma nearest (X : ι → E) (i : ι) {y : E} (hy : y ∈ past X i) :
    ‖res X i‖^2 ≤ ‖X i - y‖^2 := by
  have h := norm_sub_sq_real (X i - y) (res X i)
  rw [inner_sub_left, res_diag, perpendicular _ _ hy] at h
  nlinarith [sq_nonneg ‖X i - y - res X i‖]

private lemma triangular (X : ι → E) (i : ι) :
    ∃ c : ι → ℝ, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
      res X i = ∑ j, c j • X j := by
  have aux (y : E) (hy : y ∈ past X i) :
      ∃ c : ι → ℝ, (∀ j, i ≤ j → c j = 0) ∧ y = ∑ j, c j • X j := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,hk,rfl⟩ := hy
      change k < i at hk
      refine ⟨fun j => if k = j then 1 else 0, fun j hj => if_neg (hk.trans_le hj).ne, ?_⟩
      simp [ite_smul]
    | zero => exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c,hc,rfl⟩ := ha
      obtain ⟨d,hd,rfl⟩ := hb
      exact ⟨fun j => c j + d j, fun j h => by simp [hc _ h, hd _ h],
        by simp [add_smul, sum_add_distrib]⟩
    | smul r a _ ha =>
      obtain ⟨c,hc,rfl⟩ := ha
      exact ⟨fun j => r * c j, fun j h => by simp [hc _ h], by simp [MulAction.mul_smul, smul_sum]⟩
  obtain ⟨c,hc,he⟩ := aux _ (pmem X i)
  refine ⟨fun j => (if i = j then 1 else 0) - c j, by simp [hc i le_rfl],
    fun j h => by simp [h.ne, hc _ h.le], ?_⟩
  simp [res, he, sub_smul, ite_smul, sum_sub_distrib]

theorem gram_det (X : ι → E) : (gram X).det = ∏ i, ‖res X i‖^2 := by
  choose c hdiag hlo he using triangular X
  let T : Matrix ι ι ℝ := Matrix.of c
  have ht : T.det = 1 := by
    rw [Matrix.det_of_lowerTriangular T (fun i j h => hlo i j h)]
    simp [T, hdiag]
  have eq : T * gram X * Tᵀ = Matrix.diagonal (fun i => ‖res X i‖^2) := by
    ext i j
    have h : ⟪res X i,res X j⟫ = Matrix.diagonal (fun i => ‖res X i‖^2) i j := by
      by_cases hij : i = j
      · subst j; rw [diagonal_apply_eq, real_inner_self_eq_norm_sq]
      rw [diagonal_apply_ne _ hij, res_orth X hij]
    rw [← h, he i, he j, inner_sum]
    simp only [Matrix.mul_apply, transpose_apply, gram, T, Matrix.of_apply, real_inner_smul_right,
      sum_inner, real_inner_smul_left, mul_comm (c j _), Finset.sum_mul]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ht, one_mul, mul_one,
    Matrix.det_diagonal] at h
  exact h


private lemma agm {k q : ℕ} (hk : k ≤ q) (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i)
    {u m : ℝ} (hu : 1 ≤ u) (hm : 0 ≤ m) (hs : ∑ i, d i ≤ u*k+m) :
    ∏ i, d i ≤ (u+m/q)^q := by
  let f : Fin k ⊕ Fin (q-k) → ℝ := Sum.elim d (fun _ => 1)
  let t := u + m/q
  have ht : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (hu.trans (le_add_of_nonneg_right (by positivity)))
  have h : ∑ i, f i ≤ q*t := by
    rw [Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub hk]
    by_cases hq : q = 0
    · subst q; have : k = 0 := by omega
      subst k; simp
    have h' : (k:ℝ) ≤ q := by exact_mod_cast hk
    rw [show (q:ℝ)*t = q*u+m by unfold t; field_simp]
    nlinarith
  suffices (∏ i, f i) ≤ t^q by simpa [Fintype.prod_sum_type, f] using this
  calc
    _ ≤ ∏ i, (t*Real.exp (f i/t-1)) := by
      refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
      · cases i with
        | inl j => exact hd j
        | inr => exact zero_le_one
      rw [mul_comm, ← div_le_iff₀ ht]
      linarith [Real.add_one_le_exp (f i/t-1)]
    _ ≤ t^q := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hk, ← Real.exp_sum]
      apply mul_le_of_le_one_right (by positivity)
      rw [Real.exp_le_one_iff, sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hk, nsmul_eq_mul, mul_one,
        sub_nonpos, div_le_iff₀ ht]
      exact h

/-- A birth timestamp measures cumulative movement. Repeated payments and padding may
share a timestamp. -/
structure Jumps {q : ℕ} (X : Fin q → E) (u m : ℝ) where
  time : Fin q → ℝ
  cap : ∀ i, time i ≤ m
  start : ∀ i, ‖X i‖^2 ≤ u + time i
  step : ∀ i j, time i ≤ time j → ‖X j - X i‖^2 ≤ u + (time j - time i)

private lemma jump_sum {k : ℕ} {X : Fin k → E} {u m : ℝ} (J : Jumps X u m)
    (mono : Monotone J.time) (hm : 0 ≤ m) : ∑ i, ‖res X i‖^2 ≤ u*k+m := by
  cases k with
  | zero => simpa using hm
  | succ k =>
    have hs : ∑ i : Fin k, ‖res X i.succ‖^2 ≤
        ∑ i : Fin k, (u + (J.time i.succ - J.time i.castSucc)) := by
      apply sum_le_sum
      intro i _
      exact (nearest X _ (early X i.castSucc_lt_succ)).trans
        (J.step _ _ (mono i.castSucc_lt_succ.le))
    have tel : ∑ i : Fin k, (J.time i.succ - J.time i.castSucc) =
        J.time (Fin.last k) - J.time 0 := by
      rw [sum_sub_distrib]
      linarith [Fin.sum_univ_succ J.time, Fin.sum_univ_castSucc J.time]
    rw [sum_add_distrib, tel, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    rw [Fin.sum_univ_succ, Nat.cast_succ]
    linarith [(res_le X 0).trans (J.start 0), J.cap (Fin.last k)]


variable {q : ℕ}

def scale (X : Fin q → E) (i : Fin q) := max 1 (‖res X i‖^2)

/-- Discard the sub-unit residuals before sorting the retained rows.
The Gram determinant is invariant under the resulting change of order. -/
theorem volume {n u m : ℝ} (hn : 1 ≤ n) (hu : 1 ≤ u) (hm : 0 ≤ m)
    (X : Fin q → E) (hx : ∀ i, ‖X i‖^2 ≤ n) (J : Jumps X u m) :
    (∏ i, scale X i) ≤ (min n (u + m/q))^q := by
  have small : ∏ i, scale X i ≤ n^q := by
    simpa using (prod_le_prod (s := univ) (f := scale X) (g := fun _ => n)
      (fun _ _ => le_trans zero_le_one (le_max_left _ _))
      (fun i _ => max_le hn ((res_le X i).trans (hx i))))
  rcases le_total n (u+m/q) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  let p i := 1 < ‖res X i‖^2
  let I := {i : Fin q // p i}
  let Y (i : I) := X i.val
  let k := Fintype.card I
  have hk : k ≤ q := (Fintype.card_subtype_le p).trans_eq (Fintype.card_fin q)
  have first : ∏ i, scale X i ≤ (gram Y).det := by
    rw [← Fintype.prod_subtype_mul_prod_subtype p, gram_det]
    have trivial : ∏ i : {i // ¬ p i}, scale X i.val = 1 :=
      prod_eq_one fun i _ => max_eq_left (le_of_not_gt i.property)
    rw [trivial, mul_one]
    refine prod_le_prod (fun _ _ => le_trans zero_le_one (le_max_left _ _)) ?_
    intro i _
    rw [scale, max_eq_right (le_of_lt i.property)]
    apply nearest X i.val (y := (past Y i).starProjection (Y i))
    have mono : past Y i ≤ past X i.val := by
      apply span_mono
      rintro y ⟨j,hj,rfl⟩
      exact ⟨j.val,hj,rfl⟩
    exact mono (pmem Y i)
  let e₀ : Fin k ≃ I := (Fintype.equivFin I).symm
  let t (i : Fin k) := J.time (e₀ i).val
  let e := (Tuple.sort t).trans e₀
  let Z := Y ∘ e
  let K : Jumps Z u m := {
    time := t ∘ Tuple.sort t
    cap := fun i => J.cap (e i).val
    start := fun i => J.start (e i).val
    step := fun i j => J.step (e i).val (e j).val }
  have eq : (gram Y).det = (gram Z).det :=
    (Matrix.det_submatrix_equiv_self e (gram Y)).symm
  apply first.trans
  rw [eq, gram_det]
  exact agm hk _ (fun i => sq_nonneg _) hu hm (jump_sum K (Tuple.monotone_sort t) hm)

end OneMax.Local
