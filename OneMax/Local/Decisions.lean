import OneMax.Local.Support

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

variable (v : Tape n B) (hit : Bool)

def first (hi : i ≤ B) : Tape n i := fun j => v (j.castLE hi)

lemma first_site (hi : i ≤ B) (hj : j < i) :
    site (first v hi) j = site v j := by
  simp [site,first,hj,hj.trans_le hi]

lemma first_seen (hi : i ≤ B) (hj : j ≤ i) :
    seenAt (first v hi) j = seenAt v j :=
  image_congr fun _ ht => first_site v hi ((mem_range.mp ht).trans_le hj)

lemma first_paid (hi : i ≤ B) :
    paidIndex (first v hi) k i = paidIndex v k i := by
  apply filter_congr
  intro j hj
  have h := mem_range.mp hj
  rw [first_seen v hi h.le,first_site v hi h]

lemma first_active (hi : i ≤ B) (z : Pt) :
    active (first v hi) hit z i = active v hit z i := by
  have e (k : ℕ) : learned (first v hi) k i = learned v k i := by
    unfold learned
    rw [first_paid]
    exact image_congr fun _ ht => first_site v hi (mem_range.mp (mem_filter.mp ht).1)
  have h : hold (first v hi) hit z i ↔ hold v hit z i := by simp only [hold,e]
  unfold active
  by_cases ht : hold v hit z i
  · rw [if_pos (h.mpr ht),if_pos ht,e]
  rw [if_neg (mt h.mp ht),if_neg ht,first_seen v hi le_rfl]

/-- The receipt contains the initial score and the scores of the paid children. -/
def receipt (z : Pt) : ℤ × (Fin B → Option ℤ) :=
  (marks n ∅ z, fun t =>
    if t.val ∈ paidIndex v (limitSites hit n) B then
      some (marks n (probe v z t.val) z) else none)

lemma determines (hn : 4 ≤ n) {x y : Pt} (hx : x ⊆ range n) (hy : y ⊆ range n)
    (h : receipt v hit x = receipt v hit y) : active v hit x B = active v hit y B := by
  have e := congrArg Prod.fst h
  have he : x.card = y.card := by simp [receipt,marks] at e; omega
  apply enough v hit hn le_rfl hx hy he
  let k := limitSites hit n
  have eq (t : ℕ) (ht : t ∈ paidIndex v k B) :
      marks n (probe v x t) x = marks n (probe v x t) y := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      obtain ⟨hB,hl,_⟩ := mem_filter.mp ht
      have hx' := mem_range.mp hB
      have ha := decode v k hx'.le he (fun j hj hj' => ih j hj' hj)
      rw [(sizes v k t).2.2.2 hl.le] at ha
      have hp : probe v x t = probe v y t := by rw [probe,probe,ha]
      have hh := congrFun (congrArg Prod.snd h) ⟨t,hx'⟩
      change t ∈ paidIndex v (limitSites hit n) B at ht
      simpa [receipt,ht,hp] using hh
  exact decode v k le_rfl he (fun j hj _ => eq j hj)

def decideAt (r : ℤ × (Fin B → Option ℤ)) : Pt :=
  if a : ∃ z, z ⊆ range n ∧ receipt v hit z = r then active v hit a.choose B else ∅

/-- The decoder receives the site prefix, the initial score and a receipt listing the
scores paid for at that prefix. -/
theorem online (hn : 4 ≤ n) (hi : i ≤ B) (z : Pt) (hz : z ⊆ range n) :
    decideAt (first v hi) hit (receipt (first v hi) hit z) = active v hit z i ∧
    (paidIndex (first v hi) (limitSites hit n) i).card + 1 ≤ cutoff hit n := by
  constructor
  · have a : ∃ y, y ⊆ range n ∧ receipt (first v hi) hit y =
        receipt (first v hi) hit z := ⟨z,hz,rfl⟩
    rw [decideAt,dif_pos a]
    exact (determines _ _ hn a.choose_spec.1 hz a.choose_spec.2).trans (first_active v hit hi z)
  have hs := sizes (first v hi) (limitSites hit n) i
  rw [← hs.1,hs.2.2.1]
  unfold limitSites cutoff
  split <;> omega

end OneMax.Local.Zero
