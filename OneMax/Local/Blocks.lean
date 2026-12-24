import OneMax.Local.Uniform
import Mathlib.Logic.Equiv.Fintype

noncomputable section
namespace OneMax.Local.Panels
open Finset
open scoped Classical

variable {n L N T s : ℕ} {v : Sites n T} {e : Equiv.Perm (Fin n)}
def block (e : Equiv.Perm (Fin n)) (L : ℕ) (i : Fin n) := (e.symm i).val / L
def crowded (L : ℕ) (S : Finset (Fin n)) (e : Equiv.Perm (Fin n)) :=
  2 * (S.image (block e L)).card ≤ S.card

/-- If two targets give equal scores at both ends of each block, every block
    that meets their difference set contains at least two differing sites. -/
lemma crowded_of_equal (hl : 0 < L) (hN : n ≤ N*L) {x z y : Bits n}
    (same : coarse e x L N z = coarse e x L N y) : crowded L (diff z y) e := by
  let S := diff z y
  let f := block e L
  have two (j) (hj : j ∈ S.image f) : 2 ≤ (S.filter fun i => f i = j).card := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    have lt : f u < N := (Nat.div_lt_iff_lt_mul hl).mpr ((e.symm u).isLt.trans_le hN)
    let a := f u * L
    let b := (f u+1) * L
    have A : score (pref e x a) z = score (pref e x a) y := congrFun same ⟨_,lt.trans_le (Nat.le_succ _)⟩
    have B : score (pref e x b) z = score (pref e x b) y := congrFun same ⟨_,Nat.succ_lt_succ lt⟩
    have positive : 0 < (S.filter fun i => f i = f u).card :=
      card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    by_contra! small
    have eq := card_eq_one.mp (show (S.filter fun i => f i = f u).card = 1 by omega)
    obtain ⟨t,ht⟩ := eq
    have main := mem_filter.mp (show t ∈ S.filter fun i => f i = f u by simp [ht])
    have ne := (mem_filter.mp main.1).2
    have band (i : Fin n) : a ≤ (e.symm i).val ∧ (e.symm i).val < b ↔ f i = f u := by
      unfold a b
      rw [← Nat.le_div_iff_mul_le hl,← Nat.div_lt_iff_lt_mul hl]
      unfold f block
      omega
    have D : (score (pref e x b) z - score (pref e x b) y) -
        (score (pref e x a) z - score (pref e x a) y) ≠ 0 := by
      unfold score
      rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,
        sum_eq_single_of_mem t (mem_univ _)]
      · have l := (band t).mpr main.2
        simp only [pref,if_pos l.2,if_neg (not_lt.mpr l.1)]
        cases x t <;> cases hz : z t <;> cases hy : y t <;> simp [hz,hy] at ne ⊢
      intro i _ hit
      by_cases eq : z i = y i
      · simp [eq]
      have outside : ¬ (a ≤ (e.symm i).val ∧ (e.symm i).val < b) := by
        intro inside
        have h : i ∈ S.filter fun i => f i = f u :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,(band i).mp inside⟩
        exact hit (mem_singleton.mp (ht ▸ h))
      have ab : a ≤ b := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have l : (e.symm i).val < a ↔ (e.symm i).val < b := by omega
      simp [pref,l]
    exact D (by rw [A,B]; ring)
  have count := card_eq_sum_card_fiberwise (s := S) (t := S.image f) (f := f)
    (fun i hi => mem_image_of_mem _ hi)
  have h := sum_le_sum two
  rw [← count,sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

lemma visits_unique {e' : Equiv.Perm (Fin n)} (h : Available v e)
    (h' : Available v e') : e = e' := by
  have first (i j : Fin n) (lt : (e.symm i).val < (e.symm j).val) :
      (e'.symm i).val < (e'.symm j).val := by
    obtain ⟨t,_,u⟩ := h (e.symm j).val
    obtain ⟨a,ha,ea⟩ := (u i).mp lt
    by_contra! bad
    have ne : (e'.symm j).val ≠ (e'.symm i).val := fun eq =>
      lt.ne (congrArg (fun p => (e.symm p).val) (e'.symm.injective (Fin.ext eq.symm)))
    obtain ⟨s,_,w⟩ := h' (e'.symm i).val
    obtain ⟨b,hb,eb⟩ := (w j).mp (by omega)
    have ht : t ≤ b.val := le_of_not_gt fun z => (lt_irrefl _) ((u j).mpr ⟨b,z,eb⟩)
    exact (lt_irrefl _) ((w i).mpr ⟨a,by omega,ea⟩)
  have le (i) : (e.symm i).val ≤ (e'.symm i).val := by
    let g := fun a : Fin (e.symm i).val =>
      (⟨(e'.symm (e ⟨a.val,a.isLt.trans (e.symm i).isLt⟩)).val,
        first _ _ (by rw [Equiv.symm_apply_apply]; exact a.isLt)⟩ : Fin (e'.symm i).val)
    have inj : Function.Injective g := by
      intro a b he
      have eq := congrArg Fin.val he
      exact Fin.ext (congrArg (@Fin.val n) (e.injective (e'.symm.injective (Fin.ext eq))))
    simpa using Fintype.card_le_of_injective g inj
  have total : (∑ i, (e.symm i).val) = ∑ i, (e'.symm i).val :=
    (e.symm.sum_comp Fin.val).trans (e'.symm.sum_comp Fin.val).symm
  have eq := (Finset.sum_eq_sum_iff_of_le (s := univ) (fun i _ => le i)).mp total
  exact Equiv.symm_bijective.injective (Equiv.ext fun i => Fin.ext (eq i (mem_univ _)))

end OneMax.Local.Panels
