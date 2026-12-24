import OneMax.Local.ClumpBound

noncomputable section
namespace OneMax.Local.Panels
open Finset Real
open scoped Classical
variable {n L N T s : ℕ}

abbrev Draws (n T k : ℕ) := Fin k → Sites n T

lemma independent (E : Sites n T → Prop) (k : ℕ) [NeZero n] :
    avg (fun v : Draws n T k => flag (∀ i, E (v i))) =
    (avg fun u => flag (E u))^k := by
  induction k with
  | zero => simp [flag,avg_eq]
  | succ k ih =>
    rw [avg_cons,pow_succ]
    calc
      _ = avg (fun u => (avg fun t => flag (E t))^k * flag (E u)) := by
        congr 1
        funext u
        by_cases he : E u
        · simpa only [Fin.forall_fin_succ, Fin.cons_zero,Fin.cons_succ,he,true_and,
            flag_eq trivial,mul_one] using ih
        simp [Fin.forall_fin_succ,he,flag,avg_eq]
      _ = _ := avg_scale _ _

lemma missed [NeZero n] (ht : 3*n*log n ≤ (T:ℝ)) (k : ℕ) :
    avg (fun v : Draws n T k => flag (¬ ∀ i, covers (v i))) ≤ (k:ℝ)/n^2 := by
  induction k with
  | zero => simp [flag,avg_eq]
  | succ k ih =>
    rw [avg_cons]
    have aux (u : Sites n T) (w : Draws n T k) :
        flag (¬ ∀ i, covers ((Fin.cons u w : Draws n T (k+1)) i)) ≤ flag (¬covers u) + flag (¬ ∀ i, covers (w i)) := by
      by_cases hu : covers u
      · simp [Fin.forall_fin_succ,hu,flag]
      exact (flag_le _).trans (by rw [flag_eq hu]; linarith [flag_nn (¬ ∀ i, covers (w i))])
    apply (avg_le fun u => avg_le (aux u)).trans
    simp only [avg_add,avg_eq]
    push_cast
    rw [add_div,add_comm]
    exact add_le_add ih (cover_square ht)

def near (s L : ℕ) (v : Draws n T 6) :=
  ∃ d ∈ range s, ∃ S ∈ family n d, 0 < d ∧ ∀ i, clump L S (v i)

structure Shape (n L N s : ℕ) : Prop where
  pos : 0 < L
  full : n ≤ N * L
  upper : N * L ≤ 2*n
  range : s ≤ n
  small : ∀ d < s, 2*d ≤ n ∧ d*L ≤ n ∧ 8*scale*d*L^3 ≤ (n:ℝ)

lemma narrow [NeZero n] (H : Shape n L N s) :
    avg (fun v : Draws n T 6 => flag (near s L v)) ≤ 1/(4*(n:ℝ)) := by
  apply (union_bound (range s) (fun d (v : Draws n T 6) =>
    ∃ S ∈ family n d, 0 < d ∧ ∀ i, clump L S (v i))).trans
  have hn := NeZero.pos n
  have last : (∑ _ ∈ range s, 1/(4*(n:ℝ)^2)) ≤ 1/(4*(n:ℝ)) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
    exact_mod_cast H.range
  refine le_trans (sum_le_sum fun d hd => ?_) last
  apply (union_bound (family n d) (fun S (v : Draws n T 6) =>
    0 < d ∧ ∀ i, clump L S (v i))).trans
  by_cases h : 2 ≤ d
  · have pos : 0 < (n.choose d:ℝ) := by
      exact_mod_cast Nat.choose_pos ((mem_range.mp hd).le.trans H.range)
    rw [show 1/(4*(n:ℝ)^2) = (n.choose d:ℝ)*(1/(4*(n:ℝ)^2)/n.choose d) by field_simp,
      ← family_size,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro S hS
    simp only [show 0 < d by omega,true_and,independent]
    rw [family_size]
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    obtain ⟨a,b,c⟩ := H.small d (mem_range.mp hd)
    exact six S (mem_powersetCard.mp hS).2 h H.pos H.full H.upper a b c
  have no (S) (hS : S ∈ family n d) (v : Draws n T 6) :
      ¬ (0 < d ∧ ∀ i, clump L S (v i)) := by
    rintro ⟨p,c⟩
    have size := (mem_powersetCard.mp hS).2
    have two := (c 0).2
    have pos := card_pos.mpr ((card_pos.mp (show 0 < S.card by omega)).image
      (block (order (v 0)) L))
    unfold crowded at two
    omega
  rw [sum_eq_zero (fun S hS => by simp only [flag_no (no S hS _),avg_eq])]
  positivity

end OneMax.Local.Panels
