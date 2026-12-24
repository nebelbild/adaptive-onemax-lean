import OneMax.Local.Windows

noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n K N : ℕ} (e : Equiv.Perm (Fin n)) (x : Bits n)

/-- The sweep from x toward its complement stores every prefix. -/
def pref (k : ℕ) : Bits n :=
  fun i => if (e.symm i).val < k then !(x i) else x i

lemma actual {l : ℕ} {v : Sites n l} (h : Available v e) (k : ℕ) :
    ∃ t ≤ l, pref e x k = reset {i | ∃ j : Fin l, j.val < t ∧ v j = i} x (fun i => !(x i)) := by
  obtain ⟨t,ht,he⟩ := h k
  refine ⟨t,ht,?_⟩
  funext i
  simp [pref,reset,he]

def slab (a b : ℕ) := univ.filter fun i => a ≤ (e.symm i).val ∧ (e.symm i).val < b

lemma interval (z : Bits n) {a b : ℕ} (h : a ≤ b) :
    score (pref e x b) z - score (pref e x a) z + (slab e a b).card =
      2 * (((slab e a b ∩ diff x z).card):ℤ) := by
  rw [show ((slab e a b ∩ diff x z).card:ℤ) =
      ∑ i ∈ slab e a b ∩ diff x z, (1:ℤ) by simp,
    show ((slab e a b).card:ℤ) = ∑ _ ∈ slab e a b, (1:ℤ) by simp]
  have hI : slab e a b ∩ diff x z = univ.filter (fun i =>
      (a ≤ (e.symm i).val ∧ (e.symm i).val < b) ∧ x i ≠ z i) := by ext; simp [slab,diff]
  rw [score,score,← sum_sub_distrib,hI,slab, sum_filter, sum_filter, mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h₁ : (e.symm i).val < a
  · simp [pref,h₁,h₁.trans_le h,not_le.mpr h₁]
  by_cases h₂ : (e.symm i).val < b
  · cases hx : x i <;> cases hz : z i <;> norm_num [pref,h₁,h₂,le_of_not_gt h₁,hx,hz]
  simp [pref,h₁,h₂]

def coarse (K N : ℕ) (z : Bits n) : Fin (N+1) → ℤ :=
  fun b => score (pref e x (b.val*K)) z

def suspect (K : ℕ) (g : Fin (N+1) → ℤ) : Finset (Fin n) :=
  univ.filter fun i => ∃ j : Fin N, (e.symm i).val / K = j.val ∧
    g j.succ - g j.castSucc + (slab e (j.val*K) ((j.val+1)*K)).card > 0

lemma suspect_eq (hk : 0 < K) (hN : n ≤ N*K) (z : Bits n) :
    suspect e K (coarse e x K N z) =
    univ.filter fun i => ∃ a ∈ diff x z, (e.symm i).val/K = (e.symm a).val/K := by
  ext i
  simp only [suspect,mem_filter,mem_univ,true_and,coarse,Fin.coe_castSucc,Fin.val_succ]
  have pos (j : Fin N) : score (pref e x ((j.val+1)*K)) z -
      score (pref e x (j.val*K)) z + (slab e (j.val*K) ((j.val+1)*K)).card > 0 ↔
      ∃ a ∈ diff x z, (e.symm a).val/K = j.val := by
    rw [interval e x z (Nat.mul_le_mul_right K (Nat.le_succ _))]
    have eq : ((slab e (j.val*K) ((j.val+1)*K) ∩ diff x z).Nonempty) ↔
        ∃ a ∈ diff x z, (e.symm a).val/K = j.val := by
      simp only [Finset.Nonempty,mem_inter,slab,mem_filter,mem_univ,true_and]
      simp_rw [← Nat.le_div_iff_mul_le hk,← Nat.div_lt_iff_lt_mul hk]
      exact exists_congr fun a => by rw [and_comm]; exact and_congr_right fun _ => by omega
    rw [← eq,← card_pos]
    generalize (slab e (j.val*K) ((j.val+1)*K) ∩ diff x z).card = c
    simp
  simp_rw [pos]
  constructor
  · rintro ⟨j,hj,a,ha,he⟩
    exact ⟨a,ha,hj.trans he.symm⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨⟨_,(Nat.div_lt_iff_lt_mul hk).mpr ((e.symm i).isLt.trans_le hN)⟩,rfl,a,ha,he.symm⟩


lemma suspects (hk : 0 < K) (hN : n ≤ N*K) (z : Bits n) :
    diff x z ⊆ suspect e K (coarse e x K N z) ∧
    (suspect e K (coarse e x K N z)).card ≤ dist x z * K := by
  rw [suspect_eq e x hk hN,dist_card]
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,i,hi,rfl⟩,?_⟩
  let rank (i : Fin n) := (e.symm i).val
  let U := diff x z ×ˢ range K
  let f (a : Fin n × ℕ) := a.2 + K*(rank a.1/K)
  have inj : Function.Injective rank := fun _ _ he => e.symm.injective (Fin.ext he)
  rw [← card_image_of_injective _ inj]
  apply le_trans _ (show (U.image f).card ≤ _ from card_image_le.trans_eq (by simp [U]))
  apply card_le_card
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨a,ha,he⟩ := (mem_filter.mp hi).2
  refine mem_image.mpr ⟨(a, rank i % K), mem_product.mpr ⟨ha,mem_range.mpr (Nat.mod_lt _ hk)⟩,?_⟩
  change rank i / K = rank a / K at he
  exact (show rank i % K + K*(rank a/K) = rank i by rw [← he, Nat.mod_add_div])

lemma single (i : Fin n) (z : Bits n) :
    score (pref e x ((e.symm i).val+1)) z - score (pref e x (e.symm i).val) z =
      if x i = z i then -1 else 1 := by
  have h := interval e x z (Nat.le_succ (e.symm i).val)
  have he : slab e (e.symm i).val ((e.symm i).val+1) = {i} := by
    ext j
    simp only [slab,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h'
      apply e.symm.injective
      exact Fin.ext (by omega)
    rintro rfl; omega
  rw [he] at h
  by_cases hx : x i = z i
  · simp [diff,hx] at h ⊢; omega
  simp [diff,hx] at h ⊢; omega

/-- Abort before refinement when the charge would exceed the deterministic
cap. All other answers are functions only of scores on the saved prefixes. -/
def refineAt (K s : ℕ) (g : Fin (N+1) → ℤ) (scores : ℕ → ℤ) : Bits n :=
  let U := suspect e K g
  if U.card ≤ s*K then
    fun i => if i ∈ U ∧ scores ((e.symm i).val+1) - scores (e.symm i).val = 1
      then !(x i) else x i
  else x

theorem repair (hk : 0 < K) (hN : n ≤ N*K) (s : ℕ) (z : Bits n) (hs : dist x z ≤ s) :
    refineAt e x K s (coarse e x K N z) (fun t => score (pref e x t) z) = z := by
  obtain ⟨sub,h⟩ := suspects e x hk hN z
  unfold refineAt
  dsimp only
  rw [if_pos (h.trans (Nat.mul_le_mul_right K hs))]
  funext i
  rw [single]
  by_cases hi : x i = z i
  · simp [hi]
  have he := sub (mem_filter.mpr ⟨mem_univ i,hi⟩)
  cases hx : x i <;> cases hz : z i <;> simp_all

end OneMax.Local
