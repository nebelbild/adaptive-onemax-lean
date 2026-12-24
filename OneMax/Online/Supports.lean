import OneMax.Online.Trace

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

open OneMax.Local.Zero

variable {B : Caps}
def binary (n : ℕ) (p : Pt) : Bits n := fun i => decide (i.val ∈ p)
lemma roundtrip (z : Bits n) : binary n (supportOf z) = z := (bitsEquiv n).left_inv z

lemma back {p : Pt} (s : p ⊆ range n) : supportOf (binary n p) = p :=
  congrArg Subtype.val ((bitsEquiv n).right_inv ⟨p,mem_powerset.mpr s⟩)

def whole (R : Sites n b → Bits n → Trace n) : Zero.Path n b where
  state v p := (R v (binary n p)).state
  paid v p := (R v (binary n p)).paid
  out v p := (R v (binary n p)).out

variable {R : Sites n b → Bits n → Trace n}
lemma present {v : Sites n b} {p u : Pt} {t : ℕ} (ht : t ≤ b) :
    (whole R).made v p t u ↔
      available v {zeroBits n} (R v (binary n p)).state t u := by
  constructor
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact .inl ⟨_,mem_singleton_self _,origin.symm⟩
    exact .inr ⟨⟨i,hi.trans_le ht⟩,hi,by simp [Zero.Path.child,whole,Zero.site,hi.trans_le ht]⟩
  rintro (⟨x,hx,rfl⟩|⟨j,hj,rfl⟩)
  · exact .inl (by rw [mem_singleton.mp hx,origin])
  exact .inr ⟨j.val,hj,by simp [Zero.Path.child,whole,Zero.site]⟩

lemma same {v : Sites n b} {p u : Pt} {t : ℕ} (ht : t ≤ b)
    (hp : p ⊆ range n) (hu : u ⊆ range n) (m : (whole R).same v p u t) :
    agrees v {zeroBits n} (binary n p) (binary n u) t (R v (binary n p)) := by
  intro a hm g
  rw [back hp,back hu]
  exact m a hm ((present ht).mpr g)

theorem comparison {W : Bits n → Sites n B.B → Prop} (A : Plays .uniform B q W) :
    ∃ Z : Zero.Path n B.B, Z.Legal B.hit B.B B.B q ∧
      ∀ v z, W z v → Z.won B.hit v (supportOf z) := by
  choose R c using fun v => Can.trace A v
  refine ⟨whole R,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro v z
    exact ((c v).start (binary n z) trivial).elim (fun e => e.trans origin) (fun e => e.trans origin)
  · intro v z i hi
    simpa [whole,Zero.Path.child,Zero.site,hi] using
      (c v).moves (binary n z) trivial ⟨i,hi⟩
  · exact fun v z => (c v).count (binary n z) trivial
  · exact fun v z => (card_filter_le ..).trans_eq (card_range _)
  · exact fun v z => (card_filter_le ..).trans_eq (card_range _)
  · exact fun v z => (present le_rfl).mpr ((c v).out (binary n z) trivial)
  · exact fun v z u m => (present le_rfl).mpr ((c v).paid (binary n z) trivial u m)
  · exact fun v z u i hi hz hu _ _ m =>
      (c v).decide _ trivial _ trivial _ hi (same hi hz hu m)
  · exact fun _ v z u hz hu m => (c v).report _ trivial _ trivial (same le_rfl hz hu m)
  intro v z w
  have e := (c v).win z trivial w
  unfold Zero.Path.won
  split_ifs at * with eq
  · apply (present le_rfl).mpr
    rwa [roundtrip]
  simp only [whole,roundtrip]
  exact e

def count (n b : ℕ) (p : Zero.Tape n b × Pt → Prop) :=
  (((pairs n b).filter p).card:ℝ) / (pairs n b).card

lemma frequency (p : Zero.Tape n b × Pt → Prop) :
    rate (fun z v => p (v,supportOf z)) = count n b p := by
  let e : Sites n b × Bits n ≃ ↥(pairs n b) :=
    ⟨fun t => ⟨(t.1,supportOf t.2),mem_product.mpr ⟨mem_univ _,((bitsEquiv n) t.2).property⟩⟩,
      fun t => (t.val.1,binary n t.val.2),
      fun t => Prod.ext rfl (roundtrip _),
      fun t => Subtype.ext (Prod.ext rfl (back (mem_powerset.mp (mem_product.mp t.property).2)))⟩
  let f (t : ↥(pairs n b)) : ℝ := if p t.val then 1 else 0
  unfold rate
  rw [avg_swap]
  change avg (fun v => avg (fun z => f (e (v,z)))) = _
  rw [← avg_prod (fun t => f (e t)),avg,e.sum_comp,Fintype.card_congr e]
  simp only [f, Fintype.card_coe,count]
  rw [show (univ : Finset ↥(pairs n b)) = (pairs n b).attach by ext; simp,
    Finset.sum_attach (f := fun t => if p t then (1:ℝ) else 0),sum_boole]

theorem bounded {W : Bits n → Sites n B.B → Prop} (A : Plays .uniform B q W)
    (hn : 4 ≤ n) (hb : n ≤ B.B) :
    rate W ≤ bench n B.B ∧ (q < cutoff B.hit n →
      rate W ≤ (((possible n B.B).card - 1:ℕ):ℝ)/(pairs n B.B).card) := by
  obtain ⟨Z,L,H⟩ := comparison A
  have l : rate W ≤ ((wins Z B.hit).card:ℝ) / (pairs n B.B).card := by
    rw [show ((wins Z B.hit).card:ℝ) / (pairs n B.B).card =
      rate (fun z v => Z.won B.hit v (supportOf z)) from
        (frequency (fun t => Z.won B.hit t.1 t.2)).symm]
    apply avg_le; intro z; apply avg_le; intro v
    by_cases he : W z v
    · rw [flag_eq (H v z he)]; exact flag_le _
    rw [flag_no he]; exact flag_nn _
  refine ⟨l.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (count_all L)))
    (by positivity)),fun hq => l.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))⟩
  have h' : wins Z B.hit ⊂ possible n B.B :=
    ⟨count_all L,fun sub => hq.not_ge (necessary hn hb L ((all_iff ..).mp sub))⟩
  have := card_lt_card h'
  omega

end OneMax.Local.Online
