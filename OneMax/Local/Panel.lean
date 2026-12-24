import OneMax.Local.Necessary

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

variable (v : Tape n B) (k : ℕ)

/-- Indices of paid children and the distinct sites learned at those indices. -/
def paidIndex (i : ℕ) := (range i).filter fun t =>
  (seenAt v t).card < k ∧ site v t ∉ seenAt v t
def learned (i : ℕ) := (paidIndex v k i).image (site v)

lemma pick (i : ℕ) : paidIndex v k (i+1) =
    if (seenAt v i).card < k ∧ site v i ∉ seenAt v i
    then insert i (paidIndex v k i) else paidIndex v k i := by
  simp [paidIndex,range_add_one,filter_insert]

lemma sizes (i : ℕ) :
    (learned v k i).card = (paidIndex v k i).card ∧
    learned v k i ⊆ seenAt v i ∧
    (learned v k i).card = min k (seenAt v i).card ∧
    ((seenAt v i).card ≤ k → learned v k i = seenAt v i) := by
  induction i with
  | zero => simp [learned,paidIndex,seenAt]
  | succ i ih =>
    obtain ⟨e,h,d,f⟩ := ih
    rw [show learned v k (i+1) = (paidIndex v k (i+1)).image (site v) from rfl,pick,seen_step]
    by_cases a : site v i ∈ seenAt v i
    · simp only [a,not_true_eq_false,and_false,if_false,insert_eq_of_mem a]
      exact ⟨e,h,d,f⟩
    by_cases b : (seenAt v i).card < k
    · have u : i ∉ paidIndex v k i := by simp [paidIndex]
      rw [if_pos ⟨b,a⟩,image_insert,show (paidIndex v k i).image (site v) =
        seenAt v i from f b.le,card_insert_of_notMem a,card_insert_of_notMem u]
      rw [f b.le] at e
      simp [e]; omega
    rw [if_neg (fun h => b h.1),card_insert_of_notMem a]
    exact ⟨e,h.trans (subset_insert ..), d.trans (by omega),fun he => by omega⟩

lemma fixed_after (i : ℕ) (h : k ≤ (seenAt v i).card) :
    learned v k (i+1) = learned v k i := by
  unfold learned
  rw [pick,if_neg (fun a => (not_lt.mpr h) a.1)]

/-- The paid answers in a prefix determine the ones among the sites learned there. -/
def probe (z : Pt) (i : ℕ) := insert (site v i) (seenAt v i ∩ z)
def charges (z : Pt) := insert (∅ : Pt) ((paidIndex v k B).image (probe v z))
lemma charge_count (z : Pt) : (charges v k z).card ≤ k+1 := by
  have hs := sizes v k B
  have le := card_image_le (f := probe v z) (s := paidIndex v k B)
  apply (card_insert_le ..).trans
  omega

lemma change (n : ℕ) {s z : Pt} (hs : s ⊆ z) (a : i ∉ s) :
    marks n (insert i s) z = (n:ℤ) - z.card + s.card + (if i ∈ z then 1 else -1) := by
  unfold marks
  by_cases h : i ∈ z
  · have sub := insert_subset h hs
    rw [inter_eq_left.mpr sub,card_insert_of_notMem a,if_pos h]
    push_cast; ring
  have he : insert i s ∩ z = s := by ext t; simp; grind
  rw [he,card_insert_of_notMem a,if_neg h]
  push_cast; ring

lemma same_flag {p r : Prop} [Decidable p] [Decidable r] {a : ℤ}
    (h : a + (if p then 1 else -1) = a + (if r then 1 else -1)) : p ↔ r := by
  have he := add_left_cancel h
  split_ifs at he <;> first | omega | exact iff_of_true ‹_› ‹_› | exact iff_of_false ‹_› ‹_›

lemma decode {z y : Pt} (hi : i ≤ B) (he : z.card = y.card)
    (hp : ∀ t ∈ paidIndex v k B, t < i →
      marks n (probe v z t) z = marks n (probe v z t) y) :
    learned v k i ∩ z = learned v k i ∩ y := by
  induction i with
  | zero => simp [learned,paidIndex]
  | succ i ih =>
    have dest := ih (by omega) (fun t ht h => hp t ht (by omega))
    unfold learned
    rw [pick]; split
    · next h =>
      have eq := (sizes v k i).2.2.2 h.1.le
      rw [eq] at dest
      have hs := hp i (mem_filter.mpr ⟨mem_range.mpr hi,h⟩) (by omega)
      have ha : site v i ∉ seenAt v i ∩ z := fun u => h.2 (mem_inter.mp u).1
      have sub : seenAt v i ∩ z ⊆ y := by rw [dest]; exact inter_subset_right
      unfold probe at hs
      rw [change n inter_subset_right ha,change n sub ha,he] at hs
      have ex : site v i ∈ z ↔ site v i ∈ y := same_flag hs
      rw [image_insert,show (paidIndex v k i).image (site v) = seenAt v i from eq]
      ext t
      have hh := Finset.ext_iff.mp dest t
      simp only [mem_inter,mem_insert] at hh ⊢
      by_cases et : t = site v i
      · simpa only [et, true_or, true_and] using ex
      simp only [et, false_or]
      exact hh
    exact dest

end OneMax.Local.Zero
