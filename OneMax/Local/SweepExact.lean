import OneMax.Local.Endgame

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

def strategy (n B : ℕ) (hit : Bool) : Path n B where
  state v z i := active v hit z i
  paid v z := charges v (limitSites hit n) z
  out v z := active v hit z B

variable (v : Tape n B) (hit : Bool) (z : Pt)
lemma start : active v hit z 0 = ∅ := by simp [active,learned,paidIndex,seenAt]
lemma made_parent (i : ℕ) :
    (strategy n B hit).made v z i (active v hit z i) := by
  induction i with
  | zero => exact .inl (start ..)
  | succ i ih =>
    rcases step v hit z i with he|⟨ha,e⟩
    · rw [he]
      exact ih.imp_right fun ⟨k,hk,h⟩ => ⟨k,by omega,h⟩
    refine Or.inr ⟨i,by omega,?_⟩
    simp [Path.child,strategy,toggle,ha,e]

lemma pay_new {t : ℕ} (ht : t ∈ paidIndex v (limitSites hit n) B) :
    probe v z t = (strategy n B hit).child v z t := by
  obtain ⟨_,hlt,hn⟩ := mem_filter.mp ht
  have ha : site v t ∉ seenAt v t ∩ z := fun a => hn (mem_inter.mp a).1
  simp [probe,Path.child,strategy,stage v hit z hlt.le,toggle,ha]

lemma budget_parent (i : ℕ) :
    ((range i).filter fun j => active v hit z (j+1) ≠ active v hit z j).card =
      (active v hit z i).card := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [range_add_one,filter_insert]
    rcases step v hit z i with e|⟨ha,e⟩
    · simpa [e]
    have he : active v hit z (i+1) ≠ active v hit z i := by
      intro he
      exact ha (show site v i ∈ active v hit z i by rw [← he,e]; simp)
    rw [if_pos he,card_insert_of_notMem (by simp),ih,e,card_insert_of_notMem ha]

lemma active_inside (i : ℕ) : active v hit z i ⊆ seenAt v i := by
  unfold active
  split
  · exact inter_subset_left.trans (sizes v _ _).2.1
  exact inter_subset_left

lemma uphill (i : ℕ) :
    marks n (active v hit z i) z ≤ marks n (active v hit z (i+1)) z := by
  rcases step v hit z i with e|⟨ha,e⟩
  · exact le_of_eq (by rw [e])
  have sub := active_sub v hit z (i+1)
  rw [e] at sub
  rw [e,change _ (active_sub v hit z i) ha,if_pos (sub (mem_insert_self ..))]
  rw [marks,inter_eq_left.mpr (active_sub v hit z i)]
  omega

lemma causal (hn : 4 ≤ n) {y : Pt} (hi : i ≤ B) (hz : z ⊆ range n)
    (hy : y ⊆ range n) (h : (strategy n B hit).same v z y i) :
    active v hit z i = active v hit y i := by
  have he := h ∅ (mem_insert_self ..) (.inl rfl)
  have sizes' : z.card = y.card := by simp [marks] at he; omega
  apply enough v hit hn hi hz hy sizes'
  apply decode v _ hi sizes'
  intro t ht hti
  exact h _ (mem_insert_of_mem (mem_image_of_mem _ ht))
    (Or.inr ⟨t,hti,pay_new v hit z ht⟩)

theorem feasible {P w : ℕ} (hn : 4 ≤ n) (hP : n ≤ P) :
    (strategy n B hit).Legal hit P w (cutoff hit n) where
  initial v y := start v hit y
  moves v y j _ := by
    rcases step v hit y j with e|⟨ha,e⟩
    · exact .inl e
    right; simp [strategy,Path.child,toggle,e,ha]
  budget v y := by
    apply (charge_count v (limitSites hit n) y).trans
    unfold limitSites cutoff; split <;> omega
  parents v y := by
    unfold Path.changes
    simp only [strategy,budget_parent]
    apply le_trans (card_le_card ((active_inside v hit y B).trans (domain v le_rfl)))
    simpa using hP
  worsening v y := by simp [Path.losses,strategy,not_lt.mpr (uphill v hit y _)]
  returns v y := made_parent v hit y B
  scores v y p hp := by
    rcases mem_insert.mp hp with e|hm
    · exact .inl e
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact .inr ⟨t,mem_range.mp (mem_filter.mp ht).1,pay_new v hit y ht⟩
  decision v x y j hj hx hy _ _ h := causal v hit x hn hj hx hy h
  report _ v x y hx hy h := causal v hit x hn le_rfl hx hy h

end OneMax.Local.Zero
