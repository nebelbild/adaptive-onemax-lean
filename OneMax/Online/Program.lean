import OneMax.Online.Machine

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

/-- A decision tree whose branches record scores and site symbols. -/
inductive Program (n : ℕ) where
  | stop (p : Bits n)
  | pay (p : Bits n) (next : ℤ → Program n)
  | take (next : Program n)
  | offer (i : Fin n) (next : Fin n → Program n)

namespace Program

/-- `none` records an illegal move, `some false` a legal miss. -/
def outcome (r : Rule) (h : Bool) (z : Bits n) (c : Program n) :
    Bits n → Bits n → Finset (Bits n) → ℕ → ℕ → ℕ → {b : ℕ} → Sites n b → Option Bool :=
  Program.rec (motive := fun _ => Bits n → Bits n → Finset (Bits n) →
    ℕ → ℕ → ℕ → {b : ℕ} → Sites n b → Option Bool)
    (fun p _ _ G _ _ _ {_} _ =>
      if live h G z then
        if p ∈ G then some (decide (h = false ∧ p = z)) else none
      else some true)
    (fun p _ k x y G a d q {_} v =>
      if live h G z then
        if p ∈ G ∧ 0 < q then k (score p z) x y G a d (q-1) v else none
      else some true)
    (fun _ k x y G a d q {_} v =>
      if live h G z then
        if x ≠ y ∧ 0 < a ∧ cost x y z ≤ d then k y y G (a-1) (d-cost x y z) q v else none
      else some true)
    (fun i _ k x _ G a d q {b} v =>
      if live h G z then
        match b, v with
        | 0, _ => none
        | _+1, w =>
          let p := propose x (site r i (w 0))
          k (w 0) x p (insert p G) a d q (fun j => w j.succ)
      else some true) c

lemma ended (p : Program n) (z : Bits n) (v : Sites n b) (d : ℕ)
    (l : ¬ live h G z) : outcome r h z p x y G a d q v = some true := by
  cases p <;> simp [outcome,l]

def Good (r : Rule) (h : Bool) (D : Bits n → Prop) (x y : Bits n) (G : Finset (Bits n))
    (a : ℕ) (d : Bits n → ℕ) (q : ℕ) (W : Bits n → Sites n b → Prop) (p : Program n) :=
  ∀ z, D z → ∀ v : Sites n b,
    outcome r h z p x y G a (d z) q v ≠ none ∧
    (W z v → outcome r h z p x y G a (d z) q v = some true)

lemma compile (A : Can r h D x y G a d q W) : ∃ p, Good r h D x y G a d q W p := by
  induction A with
  | @stop b D x y G a d q W p hp ok =>
    refine ⟨.stop p,fun z hz v => ?_⟩
    by_cases l : live h G z
    · simpa [outcome,l,hp] using ok z hz l v
    simp [outcome,l]
  | @pay b D x y G a d q W p hp _ ih =>
    choose k H using ih
    refine ⟨.pay p k,fun z hz v => ?_⟩
    by_cases l : live h G z
    · simpa [outcome,l,hp] using H _ z ⟨hz,rfl⟩ v
    simp [outcome,l]
  | @take b D x y G a d q W ne ok _ ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨.take k,fun z hz v => ?_⟩
    by_cases l : live h G z
    · simpa [outcome,l,ne,ok z hz l] using hk z hz v
    simp [outcome,l]
  | @offer b D x y G a d q W i _ ih =>
    choose k H using ih
    refine ⟨.offer i k,fun z hz v => ?_⟩
    have hv : Fin.cons (v 0) (fun j : Fin b => v j.succ) = v := by
      ext j; refine Fin.cases ?_ (fun t => ?_) j <;> simp
    by_cases l : live h G z
    · simpa [outcome,l,hv] using H (v 0) z hz (fun j => v j.succ)
    simp [outcome,l]

end Program

namespace Program

theorem sound [NeZero n] {p : Program n} (A : Good r h D x y G a d q W p)
    (hx : x ∈ G) (hy : y ∈ G) : Can r h D x y G a d q W := by
  induction p generalizing b D x y G a d q with
  | stop p =>
    by_cases hp : p ∈ G
    · apply Can.stop p hp
      intro z hz l v
      simpa [outcome,l,hp] using (A z hz v).2
    apply Can.stop _ hx
    intro z hz l v
    have e := (A z hz v).1
    simp [outcome,l,hp] at e
  | pay p k ih =>
    by_cases e : ∃ z, D z ∧ live h G z
    · obtain ⟨z,hz,l⟩ := e
      have yes : p ∈ G ∧ 0 < q := by
        by_contra no
        have e := (A z hz (fun _ => 0)).1
        simp only [outcome,if_pos l,if_neg no,ne_eq,not_true_eq_false] at e
      cases q with
      | zero => simp at yes
      | succ q =>
        apply Can.pay _ yes.1
        intro u
        apply ih u _ hx hy
        rintro t ⟨ht,rfl⟩ v
        by_cases g : live h G t
        · simpa [outcome,g,yes.1] using A t ht v
        simp [ended _ _ _ _ g]
    exact .stop _ hx fun z hz l => (e ⟨z,hz,l⟩).elim
  | take k ih =>
    by_cases e : ∃ z, D z ∧ live h G z
    · have valid (z) (hz : D z) (l : live h G z) :
          x ≠ y ∧ 0 < a ∧ cost x y z ≤ d z := by
        by_contra no
        have f := (A z hz (fun _ => 0)).1
        simp only [outcome,if_pos l,if_neg no,ne_eq,not_true_eq_false] at f
      obtain ⟨z,hz,l⟩ := e
      obtain ⟨ne,al,_⟩ := valid z hz l
      cases a with
      | zero => omega
      | succ a =>
        apply Can.take ne (fun t ht g => (valid t ht g).2.2)
        apply ih _ hy hy
        intro t ht v
        by_cases g : live h G t
        · simpa [outcome,g,ne,(valid t ht g).2.2] using A t ht v
        simp [ended _ _ _ _ g]
    exact .stop _ hx fun z hz l => (e ⟨z,hz,l⟩).elim
  | offer i k ih =>
    cases b with
    | zero =>
      apply Can.stop _ hx
      intro z hz l v
      have e := (A z hz v).1
      simp [outcome,l] at e
    | succ b =>
      apply Can.offer i
      intro j
      apply ih j _ (mem_insert_of_mem hx) (mem_insert_self ..)
      intro z hz v
      by_cases l : live h G z
      · simpa [outcome,l] using A z hz (Fin.cons j v)
      have dead : ¬live h (insert (propose x (site r i j)) G) z :=
        fun t => l (t.imp_right fun no hg => no (mem_insert_of_mem hg))
      simp [ended _ _ _ _ dead]

end Program

def run (r : Rule) (B : Caps) (q : ℕ) (p : Program n) (z : Bits n) (v : Sites n B.B) :=
  p.outcome r B.hit z (zeroBits n) (zeroBits n) {zeroBits n} B.P B.w q v

def Legal (r : Rule) (B : Caps) (q : ℕ) (p : Program n) :=
  ∀ z v, run r B q p z v ≠ none

def succeeds (r : Rule) (B : Caps) (q : ℕ) (p : Program n) (z : Bits n) (v : Sites n B.B) :=
  run r B q p z v = some true

theorem correspondence [NeZero n] {B : Caps} {W : Bits n → Sites n B.B → Prop} :
    Plays r B q W ↔ ∃ p : Program n, Legal r B q p ∧
      ∀ z v, W z v → succeeds r B q p z v := by
  constructor
  · intro t
    obtain ⟨p,hp⟩ := Program.compile t
    exact ⟨p,fun z v => (hp z trivial v).1,fun z v => (hp z trivial v).2⟩
  rintro ⟨p,l,w⟩
  apply Program.sound (p := p) _ (mem_singleton_self _) (mem_singleton_self _)
  exact fun z _ v => ⟨l z v,w z v⟩

end OneMax.Local.Online
