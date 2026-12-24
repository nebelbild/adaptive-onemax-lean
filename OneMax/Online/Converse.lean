import OneMax.Online.Capacity

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

variable {B : Caps}

lemma Can.fixed (A : Can r h D x y G a d q W) (v : Sites n b)
    {m : ℕ} (F : Filed G x m) (o : zeroBits n ∈ G)
    (move : x ≠ y → dist y x = 1)
    (mB : m + b ≤ B.B) (pending : x ≠ y → m+b < B.B) (mP : m+a ≤ B.P)
    (mw : ∀ z, D z → live h G z → m + 2*(d z:ℤ) ≤ score x z + 2*(B.w:ℤ))
    (room : G.card + b ≤ B.B + 1) :
    Nonempty (Book (fun z => D z ∧ live h G z ∧ W z v) G h (B.K n - G.card) q (B.M n)) := by
  induction A generalizing m with
  | @stop b D x y G a d q W p _ ok =>
    refine ⟨⟨fun _ => 0, fun _ _ => zeroBits n,?_,?_,fun _ _ _ _ _ _ _ => rfl,?_⟩⟩
    · rintro z ⟨hz,l,w⟩
      simp [(ok z hz l v w).1]
    · rintro z ⟨hz,l,_⟩
      apply Stored.make F _ o
      have := mw z hz l
      have := (score_range x z).2
      unfold Caps.M
      omega
    rintro z ⟨hz,l,w⟩ u ⟨hu,k,t⟩ _ _
    exact (ok z hz l v w).2.symm.trans (ok u hu k v t).2
  | @pay b D x y G a d q W p hp _ ih =>
    refine ⟨Book.prepend p hp fun t => ?_⟩
    have e : (fun z => (D z ∧ live h G z ∧ W z v) ∧ score p z = t) =
        (fun z => (D z ∧ score p z = t) ∧ live h G z ∧ W z v) := by
      funext z; apply propext; tauto
    rw [e]
    exact Classical.choice (ih t v F o move mB pending mP (fun z hz => mw z hz.1) room)
  | @take b D x y G a d q W ne ok _ ih =>
    have he := move ne
    apply ih v (F.move he) o (fun e => (e rfl).elim) (by have := pending ne; omega)
      (fun e => (e rfl).elim) (by omega) _ room
    intro z hz l
    have h1 := mw z hz l
    have h2 := ok z hz l
    have h3 := jump z ((symm_dist _ _).trans he)
    dsimp only
    unfold cost at *
    split_ifs at * <;> omega
  | @offer b D x y G a d q W i _ ih =>
    let p := propose x (site r i (v 0))
    let t := fun j : Fin b => v j.succ
    have hv : Fin.cons (v 0) t = v := by ext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp [t]
    by_cases he : ∃ z, D z ∧ live h G z
    · obtain ⟨z,hz,l⟩ := he
      have le : m ≤ B.M n := by
        have := mw z hz l
        have := (score_range x z).2
        unfold Caps.M
        omega
      have f' : Filed (insert p G) x m := F.add _
      have room' : (insert p G).card + b ≤ B.B + 1 := by
        have := card_insert_le p G
        omega
      have tail := ih _ t f' (mem_insert_of_mem o) (fun _ => propose_one ..)
        (by omega) (fun _ => by omega) mP
        (fun z hz l => mw z hz (l.imp_right fun e he => e (mem_insert_of_mem he))) room'
      change Nonempty (Book (fun z => D z ∧ live h (insert p G) z ∧
        W z (Fin.cons (v 0) t)) (insert p G) h (B.K n - (insert p G).card) q (B.M n)) at tail
      -- Repeated proposals do not increment the first-visit rank.
      by_cases seen : p ∈ G
      · rwa [insert_eq_of_mem seen,hv] at tail
      have fit := f'.capacity (B := B) le (by omega)
      have cnt := card_insert_of_notMem seen
      rw [show B.K n - G.card = B.K n - (insert p G).card + 1 by omega]
      refine ⟨Book.birth F le o p ?_⟩
      have e : (fun z => (D z ∧ live h G z ∧ W z v) ∧ (h = false ∨ z ≠ p)) =
          (fun z => D z ∧ live h (insert p G) z ∧ W z (Fin.cons (v 0) t)) := by
        funext z; rw [hv]; simp only [live, mem_insert]; apply propext; tauto
      rw [e]
      exact Classical.choice tail
    refine ⟨⟨fun _ => 0,fun _ _ => zeroBits n,?_,?_,?_,?_⟩⟩ <;>
      rintro z ⟨hz,l,_⟩ <;> exact (he ⟨z,hz,l⟩).elim

lemma Plays.replay {W : Bits n → Sites n B.B → Prop} (A : Plays r B q W) (v : Sites n B.B) :
    Nonempty (Replay (univ.filter fun z => W z v) q 1 (B.M n) (B.H n)) := by
  let o := zeroBits n
  have f : Filed {o} o 0 := ⟨fun _ => o,rfl,rfl,by simp [self],by simp [self]⟩
  have t := Can.fixed (B := B) A v f (mem_singleton_self _) (fun e => (e rfl).elim)
    (by omega) (fun e => (e rfl).elim) (by omega)
    (fun z _ _ => by have := (score_range o z).1; unfold o at *; dsimp; omega)
    (by simp [Nat.add_comm])
  have k : Nonempty (Book (fun z => W z v) {o} B.hit (B.K n) q (B.M n)) := by
    rw [show B.K n = B.K n - 1 + 1 by have := B.K_pos n; omega]
    refine ⟨Book.birth f (Nat.zero_le _) (mem_singleton_self _) o ?_⟩
    simp only [insert_eq_of_mem (mem_singleton_self o)]
    simpa [live,o,and_comm] using Classical.choice t
  obtain ⟨K⟩ := k
  let S := univ.filter fun z => W z v
  have yes (z : S) : W z v := (mem_filter.mp z.property).2
  let L (z : S) : Fin (B.H n) := ⟨K.label z - 1,by
    have e := K.bound z (yes z)
    unfold Caps.H
    split_ifs at * <;> omega⟩
  have same (x y : S) (hl : L x = L y) : K.label x = K.label y := by
    have u := K.bound x (yes x)
    have t := K.bound y (yes y)
    have g : K.label x - 1 = K.label y - 1 := congrArg Fin.val hl
    split_ifs at * <;> omega
  let data (z : S) := (L z,fun j => score (K.ask z j) z.val)
  have inj : Function.Injective data := by
    intro x y hxy
    exact Subtype.ext (K.sep _ (yes x) _ (yes y) (same x y (congrArg Prod.fst hxy))
      (congrFun (congrArg Prod.snd hxy)))
  refine ⟨⟨L,fun z => K.ask z,fun z => Classical.choice (K.saved z (yes z)).archive,
    fun x y he => K.prior _ (yes x) _ (yes y) (same x y he),
    fun l s => Function.extend data Subtype.val (fun _ => o) (l,s),?_⟩⟩
  exact fun z => inj.extend_apply (Subtype.val : S → Bits n) (fun _ => o) z

end OneMax.Local.Online
