import OneMax.Local.Converse
import Mathlib.Data.Nat.Choose.Central

noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]
def avg (f : α → ℝ) := (∑ i, f i) / (Fintype.card α : ℝ)
def flag (p : Prop) : ℝ := if p then 1 else 0

lemma flag_eq {p : Prop} (h : p) : flag p = 1 := if_pos h
lemma flag_no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h
lemma flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
lemma flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num

lemma avg_eq [Nonempty α] (x : ℝ) : avg (fun _ : α => x) = x := by
  have : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  simp [avg, mul_div_cancel_left₀ _ this.ne']

lemma avg_add (f g : α → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]

lemma avg_sub (f g : α → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg,sum_sub_distrib,sub_div]

lemma avg_scale (a : ℝ) (f : α → ℝ) : avg (fun i => a*f i) = a * avg f := by
  simp [avg,← mul_sum,mul_div_assoc]

lemma avg_le {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

lemma avg_bound [Nonempty α] {f : α → ℝ} {u : ℝ} (h : ∀ i, f i ≤ u) : avg f ≤ u :=
  (avg_le (g := fun _ => u) h).trans_eq (avg_eq u)

lemma avg_swap (f : α → β → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,← sum_div]
  rw [sum_comm, div_right_comm]

lemma avg_prod (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

lemma avg_cons {t : ℕ} (f : (Fin (t+1) → α) → ℝ) :
    avg f = avg (fun x => avg (fun y : Fin t → α => f (Fin.cons x y))) := by
  let e := Fin.consEquiv (fun _ : Fin (t+1) => α)
  trans avg (fun p => f (e p))
  · unfold avg
    rw [e.sum_comp, Fintype.card_congr e]
  exact avg_prod (fun p => f (e p))

omit [Fintype β] in
lemma avg_sum (s : Finset β) (f : α → β → ℝ) :
    avg (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, avg (fun a => f a b) := by
  simp only [avg,← sum_div]; rw [sum_comm]

lemma avg_sq [Nonempty α] (f : α → ℝ) : (avg f)^2 ≤ avg (fun x => (f x)^2) := by
  have hh := avg_le (f := fun x => (2*avg f)*f x - (avg f)^2)
    (g := fun x => (f x)^2) (fun x => by nlinarith [sq_nonneg (f x-avg f)])
  rw [avg_sub, avg_scale, avg_eq] at hh
  linarith

lemma union_bound {ι : Type} (I : Finset ι) (E : ι → α → Prop) :
    avg (fun a => flag (∃ i ∈ I, E i a)) ≤ ∑ i ∈ I, avg (fun a => flag (E i a)) := by
  rw [← avg_sum I (fun a i => flag (E i a))]
  apply avg_le
  intro a
  by_cases h : ∃ i ∈ I, E i a
  · obtain ⟨i,hi,he⟩ := h
    apply (flag_le _).trans
    exact (flag_eq he).symm.le.trans (single_le_sum (f := fun j => flag (E j a))
      (fun _ _ => flag_nn _) hi)
  rw [flag_no h]
  exact sum_nonneg fun _ _ => flag_nn _

end OneMax.Local
