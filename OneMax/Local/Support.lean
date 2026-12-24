import OneMax.Local.ExactValue
import OneMax.Local.Decoder

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

def supportOf (x : Bits n) : Pt := (univ.filter fun i => x i).image Fin.val

lemma mem_support (x : Bits n) (i : Fin n) :
    i.val ∈ supportOf x ↔ x i = true := by
  simp [supportOf,Fin.val_inj]

/-- The uniform distribution on subsets enumerates each target once. -/
def bitsEquiv (n : ℕ) : Bits n ≃ ↥(range n).powerset where
  toFun x := ⟨supportOf x,mem_powerset.mpr (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr i.isLt)⟩
  invFun z i := decide (i.val ∈ z.val)
  left_inv x := by funext i; simp [mem_support]
  right_inv z := by
    apply Subtype.ext
    ext j
    by_cases h : j < n
    · simpa only [decide_eq_true_eq] using
        mem_support (n := n) (fun i => decide (i.val ∈ z.val)) ⟨j,h⟩
    have hz : j ∉ z.val := fun a => h (mem_range.mp ((mem_powerset.mp z.property) a))
    rw [iff_false_intro hz]
    simp [supportOf]
    intro i _ he; exact h (he ▸ i.isLt)

lemma support_card (x : Bits n) :
    ((supportOf x).card:ℤ) = coinSum (fun _ => true) x := by
  rw [supportOf,card_image_of_injective _ Fin.val_injective]
  simp [coinSum,sum_boole]

lemma intersection (x z : Bits n) :
    ((supportOf x ∩ supportOf z).card:ℤ) = coinSum x z := by
  have h : supportOf x ∩ supportOf z = supportOf (fun i => x i && z i) := by
    unfold supportOf
    rw [← Finset.image_inter _ _ Fin.val_injective]
    congr 1
    ext i; simp
  rw [h,support_card]
  simp [coinSum]

lemma exact_score (x z : Bits n) :
    marks n (supportOf x) (supportOf z) = score x z := by
  rw [as_mass,marks,intersection,support_card,support_card]

lemma toggle_at (x : Bits n) (i j : Fin n) :
    j.val ∈ toggle (supportOf x) i.val ↔ (Function.update x i (!x i)) j = true := by
  by_cases h : j = i
  · subst j
    cases e : x i <;> simp [toggle,mem_support,e]
  rw [bit_eq (Fin.val_ne_of_ne (Ne.symm h)),mem_support,Function.update_of_ne h]

lemma pair_count (n B : ℕ) : (pairs n B).card = n^B * 2^n := by
  simp [pairs,Tape]

/-- With `U` sites unvisited, the optimal success probability is `2^(-U)`. -/
theorem at_sites (hn : 4 ≤ n) (v : Tape n B) (hit : Bool) :
    let s := ((range n).powerset.filter fun z => (strategy n B hit).won hit v z)
    (s.card:ℝ)/2^n = 1 / 2^(n - (seenAt v B).card) := by
  intro s
  have h : s = (seenAt v B).powerset := by
    ext z
    simp only [s,mem_filter,mem_powerset]
    refine ⟨fun a => ?_,fun hz => ⟨hz.trans (domain v le_rfl),achieves n B hit v z hz⟩⟩
    have L := feasible (B := B) (w := 0) hit hn le_rfl
    exact L.reachable le_rfl (L.success a.2)
  have le : (seenAt v B).card ≤ n := by simpa using card_le_card (domain v le_rfl)
  rw [h,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.add_sub_of_le le,one_mul]

end OneMax.Local.Zero
