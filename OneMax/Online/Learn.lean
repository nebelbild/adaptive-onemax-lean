import OneMax.Online.Supports
import OneMax.Online.Chosen

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

open OneMax.Local.Zero

def possibleAt (S : Pt) (z : Bits n) (v : Sites n b) :=
  supportOf z ⊆ S ∪ (seen v).image Fin.val

lemma edge (v : Sites n b) : (seen v).image Fin.val = seenAt v b := by
  ext i
  constructor
  · intro hi
    obtain ⟨_,h,rfl⟩ := mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,by simp [Zero.site]⟩
  intro hi
  obtain ⟨j,h,rfl⟩ := mem_image.mp hi
  have t := mem_range.mp h
  exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨j,t⟩ : Fin b)),by simp [Zero.site,t]⟩

lemma waitFor [NeZero n] (hx : x ∈ G)
    (ready : ∀ z, D z → z ∉ G → ∀ v, W z v → ∃ i ∈ seen v, propose x i = z) :
    Can .uniform true D x y G a d q W := by
  induction b generalizing y G with
  | zero =>
    apply Can.stop _ hx
    rintro z hz l v w
    have hg : z ∉ G := by simpa [live] using l
    simpa [seen] using ready z hz hg v w
  | succ b ih =>
    apply Can.offer 0
    intro i
    simp only [site,reduceCtorEq,if_false]
    apply ih (mem_insert_of_mem hx)
    intro z hz hl v w
    obtain ⟨j,hj,t⟩ := ready z hz (fun e => hl (mem_insert_of_mem e)) (Fin.cons i v) w
    rw [seen_cons] at hj
    rcases mem_insert.mp hj with rfl|m
    · exact (hl (mem_insert.mpr (.inl t.symm))).elim
    exact ⟨j,m,t⟩

lemma knownBit {S : Pt} (m : ℕ) (i : Fin n) (fresh : i.val ∉ S)
    (loc : ∀ z, D z → S ∩ supportOf z = supportOf x)
    (size : ∀ z, D z → (supportOf z).card = m) (u : ℤ) :
    ∀ z, D z → score (propose x i) z = u → ∀ t, D t → score (propose x i) t = u →
      (i.val ∈ supportOf z ↔ i.val ∈ supportOf t) := by
  have eq (z) (hz : D z) : score (propose x i) z = (n:ℤ)-m+(supportOf x).card +
      (if i.val ∈ supportOf z then 1 else -1) := by
    have sub : supportOf x ⊆ supportOf z := (loc z hz) ▸ inter_subset_right
    have ne : i.val ∉ supportOf x := by rw [← loc z hz]; exact fun e => fresh (mem_inter.mp e).1
    rw [← exact_score,flip,toggle,if_neg ne,Zero.change n sub ne,size z hz]
  intro z hz f t ht g
  rw [eq z hz] at f
  rw [eq t ht] at g
  split_ifs at f g <;> first | omega | tauto

lemma grow {S : Pt} (hs : S ⊆ range n) (i : Fin n) (fresh : i.val ∉ S) (hx : x ∈ G)
    (loc : ∀ z, D z → S ∩ supportOf z = supportOf x) (ha : n ≤ S.card+a)
    (sameBit : ∀ z, D z → ∀ t, D t → (i.val ∈ supportOf z ↔ i.val ∈ supportOf t))
    (k : ∀ x' y', x' ∈ insert (propose x i) G →
      (∀ z, D z → insert i.val S ∩ supportOf z = supportOf x') →
      ∀ a', n ≤ (insert i.val S).card+a' →
      Can .uniform h D x' y' (insert (propose x i) G) a' (fun _ => 0) q W) :
    Can .uniform h D x (propose x i) (insert (propose x i) G) a (fun _ => 0) q W := by
  have e := card_insert_of_notMem fresh
  by_cases ex : ∃ z, D z ∧ i.val ∈ supportOf z
  · obtain ⟨z,hz,mem⟩ := ex
    have yes (t) (ht : D t) := (sameBit z hz t ht).mp mem
    have ne : i.val ∉ supportOf x := by rw [← loc z hz]; exact fun t => fresh (mem_inter.mp t).1
    have may : 0 < a := by
      by_contra! bad
      have eq := eq_of_subset_of_card_le hs
        (by rw [card_range]; omega)
      exact fresh (eq.symm ▸ mem_range.mpr i.isLt)
    cases a with
    | zero => omega
    | succ a =>
      apply Can.take (by intro f; have := propose_one x i; rw [← f,self] at this; omega)
      · intro t ht _
        have sub : supportOf x ⊆ supportOf t := by rw [← loc t ht]; exact inter_subset_right
        unfold cost
        rw [← exact_score,← exact_score x,flip,toggle,if_neg ne,Zero.change n sub ne,
          if_pos (yes t ht),marks,inter_eq_left.mpr sub]
        split <;> omega
      simp only [Nat.zero_sub]
      apply k _ _ (mem_insert_self ..) _ _ (by omega)
      intro t ht
      rw [flip,toggle,if_neg ne,← loc t ht]
      ext j; simp; have := yes t ht; grind
  apply k _ _ (mem_insert_of_mem hx) _ _ (by omega)
  intro t ht
  have no : i.val ∉ supportOf t := fun m => ex ⟨t,ht,m⟩
  rw [← loc t ht]
  ext j; simp; grind

end OneMax.Local.Online
