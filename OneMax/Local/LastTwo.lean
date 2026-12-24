import OneMax.Local.SweepExact

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

variable (v : Tape n B) (k : ℕ)

/-- The first occurrence of an unlearned but visited site must be after
the paid prefix. Hence the learned set has already stopped changing. -/
lemma unseen (a : ℕ) (ha : a ∈ seenAt v B) (hu : a ∉ learned v k B) :
    ∃ t < B, site v t = a ∧ learned v k t = learned v k B := by
  let T := (range B).filter fun t => site v t = a
  obtain ⟨b,hb,he⟩ := mem_image.mp ha
  have hne : T.Nonempty := ⟨b,mem_filter.mpr ⟨hb,he⟩⟩
  let t := T.min' hne
  obtain ⟨ht,ht'⟩ := mem_filter.mp (T.min'_mem hne)
  have h : t < B := mem_range.mp ht
  refine ⟨t,h,ht',?_⟩
  have fresh : site v t ∉ seenAt v t := by
    intro hm
    obtain ⟨c,hc,ec⟩ := mem_image.mp hm
    exact (mem_range.mp hc).not_ge (T.min'_le c (mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp hc).trans h),ec.trans ht'⟩))
  have big : k ≤ (seenAt v t).card := by
    by_contra! e
    exact hu (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,e,fresh⟩,ht'⟩)
  apply eq_of_subset_of_card_le
  · exact image_mono _ (filter_subset_filter _ (range_mono h.le))
  rw [(sizes v k t).2.2.1,min_eq_left big,(sizes v k B).2.2.1]
  exact min_le_left ..

lemma sdiff_one {E z : Pt} (h : z.card = (E ∩ z).card + 1) :
    ∃ a ∈ z, a ∉ E ∧ insert a (E ∩ z) = z := by
  have h1 : (z \ (E ∩ z)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_right]; omega
  obtain ⟨a,ha⟩ := card_eq_one.mp h1
  have hm : a ∈ z \ (E ∩ z) := by rw [ha]; simp
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hm
  refine ⟨a,hz,fun he => hz' (mem_inter.mpr ⟨he,hz⟩),?_⟩
  exact eq_of_subset_of_card_le (insert_subset hz inter_subset_right)
    (by rw [card_insert_of_notMem hz',h])

theorem achieves (n B : ℕ) (hit : Bool) : (strategy n B hit).complete hit := by
  intro v z hz
  by_cases h : hold v hit z B
  · obtain ⟨rfl,he⟩ := h
    let m := limitSites true n
    obtain ⟨a,ha,hu,ei⟩ := sdiff_one he
    obtain ⟨t,ht,ht',hh⟩ := unseen v m a (hz ha) hu
    have e : hold v true z t := ⟨rfl,by rw [show learned v (limitSites true n) t = _ from hh]; exact he⟩
    have ex : active v true z t = learned v m B ∩ z := by
      rw [active,if_pos e]; exact congrArg (· ∩ z) hh
    have hx : a ∉ learned v m B ∩ z := fun h => hu (mem_inter.mp h).1
    have hc : (strategy n B true).child v z t = z := by
      change toggle (active v true z t) (site v t) = z
      rw [ex,ht',toggle,if_neg hx,ei]
    exact Or.inr ⟨t,ht,hc.symm⟩
  have e : active v hit z B = z := by rw [active,if_neg h,inter_eq_right.mpr hz]
  unfold Path.won
  split
  · simpa only [e] using made_parent v hit z B
  exact e

end OneMax.Local.Zero
