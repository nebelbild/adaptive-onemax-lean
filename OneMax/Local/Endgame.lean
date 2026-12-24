import OneMax.Local.Panel

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

def limitSites (hit : Bool) (n : ℕ) := cutoff hit n - 1

variable (v : Tape n B) (hit : Bool)
def hold (z : Pt) (i : ℕ) := hit = true ∧
  z.card = (learned v (limitSites hit n) i ∩ z).card + 1

def active (z : Pt) (i : ℕ) :=
  (if hold v hit z i then learned v (limitSites hit n) i else seenAt v i) ∩ z

lemma stage (z : Pt) (hi : (seenAt v i).card ≤ limitSites hit n) :
    active v hit z i = seenAt v i ∩ z := by
  simp [active,(sizes v (limitSites hit n) i).2.2.2 hi]

lemma active_sub (z : Pt) (i : ℕ) : active v hit z i ⊆ z := inter_subset_right

lemma step (z : Pt) (i : ℕ) :
    active v hit z (i+1) = active v hit z i ∨
      site v i ∉ active v hit z i ∧ active v hit z (i+1) = insert (site v i) (active v hit z i) := by
  have grow : (insert (site v i) (seenAt v i)) ∩ z = (seenAt v i ∩ z) ∨
      site v i ∉ seenAt v i ∩ z ∧ insert (site v i) (seenAt v i) ∩ z =
        insert (site v i) (seenAt v i ∩ z) := by
    by_cases h : site v i ∈ seenAt v i
    · left; rw [insert_eq_of_mem h]
    by_cases hz : site v i ∈ z
    · refine Or.inr ⟨fun a => h (mem_inter.mp a).1,?_⟩
      ext x; simp; grind
    left; ext x; simp; grind
  by_cases h : (seenAt v i).card < limitSites hit n
  · have h' : (seenAt v (i+1)).card ≤ limitSites hit n := by
      rw [seen_step]; exact (card_insert_le ..).trans h
    rw [stage v hit z h',stage v hit z h.le,seen_step]
    exact grow
  simp only [active,hold,fixed_after v _ i (not_lt.mp h),seen_step]
  split
  · exact .inl rfl
  exact grow

/-- With two bits left, a remaining weight of one calls for a single flip.
The hit strategy holds the parent fixed until that flip occurs. -/
lemma determined {L z y : Pt} (hn : 4 ≤ n) (hl : L ⊆ range n)
    (hc : L.card = limitSites hit n)
    (hz : z ⊆ range n) (hy : y ⊆ range n) (he : z.card = y.card)
    (ha : L ∩ z = L ∩ y) (ht : ¬(hit = true ∧ z.card = (L ∩ z).card + 1)) :
    z = y := by
  have e' : L ∪ z ⊆ range n := union_subset hl hz
  have e'' : L ∪ y ⊆ range n := union_subset hl hy
  have h1 := card_union_add_card_inter L z
  have h2 := card_union_add_card_inter L y
  rw [← ha] at h2
  have h3 := card_le_card e'
  rw [card_range] at h3
  have h4 := card_le_card (show L ∩ z ⊆ z from inter_subset_right)
  by_cases a : z.card = (L ∩ z).card
  · exact (eq_of_subset_of_card_le inter_subset_right a.le).symm.trans
      (ha.trans (eq_of_subset_of_card_le inter_subset_right (by rw [← ha,← he,a])))
  have h5 : (L ∪ z).card = n := by
    cases hit <;> simp [limitSites,cutoff] at hc ht <;> omega
  have h6 := eq_of_subset_of_card_le e' (by rw [card_range,h5])
  have h7 := eq_of_subset_of_card_le e'' (by rw [card_range]; omega)
  ext t
  have hh := Finset.ext_iff.mp ha t
  have hu := Finset.ext_iff.mp (h6.trans h7.symm) t
  simp only [mem_union,mem_inter] at hh hu
  grind

lemma enough (hn : 4 ≤ n) (hi : i ≤ B) {z y : Pt} (hz : z ⊆ range n)
    (hy : y ⊆ range n) (he : z.card = y.card)
    (ha : learned v (limitSites hit n) i ∩ z = learned v (limitSites hit n) i ∩ y) :
    active v hit z i = active v hit y i := by
  obtain ⟨_,sub,hc,hf⟩ := sizes v (limitSites hit n) i
  by_cases h : (seenAt v i).card ≤ limitSites hit n
  · rw [stage v hit z h, stage v hit y h]
    rwa [hf h] at ha
  rw [min_eq_left (not_le.mp h).le] at hc
  by_cases ht : hold v hit z i
  · have ht' : hold v hit y i := ⟨ht.1, by rw [← he,← ha]; exact ht.2⟩
    simpa only [active,if_pos ht,if_pos ht'] using ha
  rw [determined hit hn (sub.trans (domain v hi)) hc hz hy he ha ht]

end OneMax.Local.Zero
