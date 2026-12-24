import OneMax.Online.Book
import OneMax.Online.Chosen

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical

variable {n m : ℕ} {G : Finset (Bits n)} {x : Bits n} {B : Caps}

/-- Every archived point is a parent or one of its one-bit neighbors. -/
theorem Filed.capacity (F : Filed G x m) (le : m ≤ B.M n) (size : G.card ≤ B.B+1) :
    G.card ≤ B.K n := by
  obtain ⟨p,_,_,_,cover⟩ := F
  let ball := fun i => insert (p i) (univ.image (propose (p i)))
  have sub : G ⊆ (range (m+1)).biUnion ball := by
    intro u hu
    obtain ⟨i,hi,hd⟩ := cover u hu
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
    rcases hd.eq_or_lt with h|h
    · obtain ⟨j,hj⟩ := as_flip ((symm_dist _ _).trans h)
      exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,hj⟩)
    exact mem_insert.mpr (.inl (same_dist.mp (by omega)))
  refine le_min size (le_min ?_ ?_)
  · calc
      G.card ≤ _ := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _ ∈ range (m+1), (n+1) := by
        apply sum_le_sum
        intro i _
        exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
      _ ≤ _ := by simp only [sum_const,card_range,smul_eq_mul]; gcongr
  simpa [bits_card] using card_le_univ G

end OneMax.Local.Online
