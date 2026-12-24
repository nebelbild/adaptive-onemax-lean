import OneMax.Local.Binomial

noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n : ℕ}

/-- In a block with private word u, the endpoint agrees with u at every visited site
and with the starting point elsewhere. -/
def reset (S : Finset (Fin n)) (x u : Bits n) : Bits n :=
  fun i => if i ∈ S then u i else x i

def diff (z y : Bits n) : Finset (Fin n) := univ.filter fun i => z i ≠ y i

def correct (D : Finset (Fin n)) (z u : Bits n) := D.filter fun i => u i = z i

lemma dist_card (z y : Bits n) : dist z y = (diff z y).card := by
  have h (j) : (if z j = y j then 0 else 1 : ℕ) = if z j ≠ y j then 1 else 0 := by simp
  simp only [dist, diff, h, sum_boole, Nat.cast_id]

lemma equal_count (x z y u : Bits n) (S : Finset (Fin n)) :
    let D := diff z y ∩ S
    score (reset S x u) z - score (reset S x u) y =
    2 * ((correct D z u).card:ℤ) - D.card +
      ∑ i ∈ Dᶜ, ((if x i = z i then 1 else 0 : ℤ) - (if x i = y i then 1 else 0)) := by
  intro D
  have e : ((correct D z u).card:ℤ) = ∑ i ∈ D, if u i = z i then 1 else 0 := by
    simp [correct, sum_boole]
  unfold score
  rw [← sum_sub_distrib, ← sum_add_sum_compl D, e, mul_sum,
    show (D.card:ℤ) = ∑ _ ∈ D, (1:ℤ) by simp, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    have ne := (mem_filter.mp h1).2
    cases hz : z i <;> cases hy : y i <;> cases hu : u i <;>
      simp_all [reset]
  apply sum_congr rfl
  intro i hi
  by_cases h : i ∈ S
  · have eq : z i = y i := by
      by_contra hh
      exact (mem_compl.mp hi) (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,h⟩)
    rw [eq]; simp
  simp [reset,h]

lemma atom (D : Finset (Fin n)) (z : Bits n) (k : ℕ) :
    (avg (fun u => flag ((correct D z u).card = k)))^2 ≤ 2 / ((D.card:ℝ)+1) := by
  let I := univ.filter fun u : Bits n => (correct D z u).card = k
  let encode (u : Bits n) := (correct D z u, correct Dᶜ z u)
  have inj : Function.Injective encode := by
    intro x y hxy
    have same (i : Fin n) : x i = z i ↔ y i = z i := by
      by_cases h : i ∈ D
      · have he : correct D z x = correct D z y := congrArg Prod.fst hxy
        simpa [correct,h] using (show i ∈ correct D z x ↔ i ∈ correct D z y by rw [he])
      have he : correct Dᶜ z x = correct Dᶜ z y := congrArg Prod.snd hxy
      simpa [correct,h] using (show i ∈ correct Dᶜ z x ↔ i ∈ correct Dᶜ z y by rw [he])
    funext i
    have he := same i
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
  have sub : I.image encode ⊆ (D.powersetCard k) ×ˢ (Dᶜ.powerset) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset ..,(mem_filter.mp hu).2⟩,
      mem_powerset.mpr (filter_subset ..)⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj,card_product,card_powersetCard,card_powerset] at hc
  have eq : D.card + Dᶜ.card = n := by simp
  have ht : I.card^2*(D.card+1) ≤ 2*(2^n)^2 := by
    calc
      _ ≤ (D.card.choose k*2^Dᶜ.card)^2*(D.card+1) := by gcongr
      _ = (D.card.choose k)^2*(D.card+1)*(2^Dᶜ.card)^2 := by ring
      _ ≤ 2*(2^D.card)^2*(2^Dᶜ.card)^2 := by exact Nat.mul_le_mul_right _ (small_atom _ _)
      _ = _ := by rw [mul_assoc, ← mul_pow, ← pow_add, eq]
  have he : avg (fun u => flag ((correct D z u).card = k)) = I.card / (2:ℝ)^n := by
    unfold avg
    rw [bits_card,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    rw [show (I.card:ℝ) = ∑ _ ∈ I, (1:ℝ) by simp]
    unfold I
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    dsimp only [flag]; split_ifs <;> rfl
  rw [he,div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ht


def ties (x z y : Bits n) (S : Finset (Fin n)) (u : Bits n) : Prop :=
  score (reset S x u) z = score (reset S x u) y

lemma coin_collision (x z y : Bits n) (S : Finset (Fin n)) :
    (avg (fun u => flag (ties x z y S u)))^2 ≤ 2/(((diff z y ∩ S).card:ℝ)+1) := by
  by_cases hex : ∃ u, ties x z y S u
  · obtain ⟨w,hw⟩ := hex
    let D := diff z y ∩ S
    let k := (correct D z w).card
    apply le_trans _ (atom D z k)
    have hn : 0 ≤ avg (fun u => flag (ties x z y S u)) :=
      div_nonneg (sum_nonneg (fun _ _ => flag_nn _)) (by positivity)
    apply pow_le_pow_left₀ hn _ 2
    apply avg_le
    intro u
    by_cases hu : ties x z y S u
    · unfold ties at hw hu
      have he := equal_count x z y u S
      have he' := equal_count x z y w S
      dsimp only at he he'
      have h : (correct D z u).card = k := by unfold k D; omega
      rw [flag_eq h]
      exact flag_le _
    rw [flag_no hu]; exact flag_nn _
  push Not at hex
  simp_rw [fun u => flag_no (hex u), avg_eq]
  simp; positivity

end OneMax.Local
