import OneMax.Online.Learn

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

open OneMax.Local.Zero

def Single (D : Bits n → Prop) := ∀ z, D z → ∀ t, D t → z = t

lemma endgame (hn : 4 ≤ n) [NeZero n] {S : Pt} (sub : S ⊆ range n)
    (m : ℕ) (loc : ∀ z, D z → S ∩ supportOf z = supportOf x)
    (size : ∀ z, D z → (supportOf z).card = m) (hx : x ∈ G)
    (many : limitSites h n ≤ S.card) (uniq : limitSites h n < S.card → Single D) :
    Single D ∨ Can .uniform h D x y G a d q (possibleAt (b := b) S) := by
  rcases many.eq_or_lt with e|e
  · by_cases special : h = true ∧ m = (supportOf x).card + 1
    · right
      obtain ⟨rfl,eq⟩ := special
      apply waitFor hx
      intro z hz _ v ok
      obtain ⟨j,hj,fresh,g⟩ := sdiff_one (E := S)
        (show (supportOf z).card = _ from by rw [size _ hz,loc z hz,eq])
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ((mem_union.mp (ok hj)).resolve_left fresh)
      refine ⟨i,hi,supp_eq ?_⟩
      have ne : i.val ∉ supportOf x := by rw [← loc z hz]; exact fun a => fresh (mem_inter.mp a).1
      rw [flip,toggle,if_neg ne,← loc z hz,g]
    left
    intro z hz t ht
    apply supp_eq
    apply determined h hn sub e.symm
    · exact mem_powerset.mp ((bitsEquiv n) z).property
    · exact mem_powerset.mp ((bitsEquiv n) t).property
    · rw [size _ hz,size _ ht]
    · rw [loc z hz,loc t ht]
    rwa [size _ hz,loc _ hz]
  exact .inl (uniq e)

lemma learn (hn : 4 ≤ n) [NeZero n] {S : Pt} (sub : S ⊆ range n)
    (m : ℕ) (loc : ∀ z, D z → S ∩ supportOf z = supportOf x)
    (size : ∀ z, D z → (supportOf z).card = m) (hx : x ∈ G)
    (ha : n ≤ S.card+a) (hq : limitSites h n ≤ S.card+q)
    (uniq : limitSites h n < S.card → Single D) :
    Can .uniform h D x y G a (fun _ => 0) q (possibleAt (b := b) S) := by
  induction b generalizing S x y a q G D with
  | zero =>
    apply stop_at x hx
    intro z hz v ok
    have c : supportOf z ⊆ S := by simpa [possibleAt,seen] using ok
    apply supp_eq
    rw [← loc _ hz,inter_eq_right.mpr c]
  | succ b ih =>
    have early : S.card < limitSites h n ∨ Single D ∨
        Can .uniform h D x y G a (fun _ => 0) q (possibleAt (b := b+1) S) :=
      or_iff_not_imp_left.mpr fun g => endgame hn sub m loc size hx (not_lt.mp g) uniq
    rcases or_assoc.mpr early with cases'|done'
    · apply Can.offer 0
      intro i
      have e : (fun z (v : Sites n b) => possibleAt S z (Fin.cons i v)) =
          (possibleAt (b := b) (insert i.val S)) := by
        funext z v
        simp [possibleAt,seen_cons,union_insert]
      rw [e]
      simp only [site,reduceCtorEq,if_false]
      by_cases old : i.val ∈ S
      · rw [insert_eq_of_mem old]
        exact ih sub loc size (mem_insert_of_mem hx) ha hq uniq
      have fresh := card_insert_of_notMem old
      have hs : insert i.val S ⊆ range n := insert_subset (mem_range.mpr i.isLt) sub
      have cont (E : Bits n → Prop) (q' : ℕ) (le : limitSites h n ≤ (insert i.val S).card+q')
          (small : ∀ z, E z → D z) (one : limitSites h n < (insert i.val S).card → Single E)
          (bit : ∀ z, E z → ∀ t, E t → (i.val ∈ supportOf z ↔ i.val ∈ supportOf t)) :
          Can .uniform h E x (propose x i) (insert (propose x i) G) a (fun _ => 0) q'
            (possibleAt (b := b) (insert i.val S)) := by
        apply grow sub i old hx (fun z hz => loc z (small z hz)) ha bit
        intro x' y' mem st a' room
        exact ih hs st (fun z hz => size z (small z hz)) mem room le one
      rcases cases' with low|single
      · cases q with
        | zero => omega
        | succ q =>
          apply Can.pay _ (mem_insert_self ..)
          intro u
          apply cont _ q (by omega) (fun _ hz => hz.1) (fun _ => by exfalso; omega)
          exact fun z hz t ht => knownBit m i old loc size u z hz.1 hz.2 t ht.1 ht.2
      apply cont _ q (by omega) (fun _ hz => hz) (fun _ => single)
      intro z hz t ht
      rw [single z hz t ht]
    exact done'

theorem sweep (hn : 4 ≤ n) (hP : n ≤ a) :
    Can .uniform h (fun _ => True) (zeroBits n) (zeroBits n) {zeroBits n}
      a d (cutoff h n) (possibleAt (b := b) ∅) := by
  letI : NeZero n := ⟨by omega⟩
  have len : limitSites h n+1 = cutoff h n := by
    unfold limitSites cutoff; split <;> omega
  rw [← len]
  apply Can.pay _ (mem_singleton_self _)
  intro u
  refine Can.weaken (d := fun _ => 0) (W := possibleAt ∅) ?_ le_rfl
    (fun _ _ => Nat.zero_le _) le_rfl (by simp)
  apply learn hn (empty_subset _) (Int.toNat (n-u)) _ _ (mem_singleton_self _)
    (by simpa) (by simp) (by simp)
  · simp [origin]
  rintro z ⟨_,e⟩
  rw [← exact_score, origin, marks] at e
  simp at e
  omega

end OneMax.Local.Online
