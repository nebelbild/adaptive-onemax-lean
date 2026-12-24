import OneMax.Online.Machine

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

open OneMax.Local.Zero

lemma supp_eq {u t : Bits n} (e : supportOf u = supportOf t) : u = t :=
  (bitsEquiv n).injective (Subtype.ext e)

lemma origin : supportOf (zeroBits n) = ∅ := by simp [supportOf,zeroBits]

lemma flip (x : Bits n) (i : Fin n) :
    supportOf (propose x i) = toggle (supportOf x) i.val := by
  ext j
  by_cases t : j < n
  · exact (mem_support (propose x i) ⟨j,t⟩).trans (toggle_at x i ⟨j,t⟩).symm
  have f (x : Bits n) : j ∉ supportOf x :=
    fun hj => t (mem_range.mp ((mem_powerset.mp ((bitsEquiv n) x).property) hj))
  have e : j ≠ i.val := by omega
  unfold toggle
  split <;> simp [f,e]

structure Trace (n : ℕ) where
  state : ℕ → Pt
  paid : Finset Pt
  out : Pt

def available (v : Sites n b) (G : Finset (Bits n)) (s : ℕ → Pt) (t : ℕ) (p : Pt) :=
  (∃ x ∈ G, p = supportOf x) ∨
    ∃ j : Fin b, j.val < t ∧ p = toggle (s j.val) (v j).val

variable {v : Sites n b}
def agrees (v : Sites n b) (G : Finset (Bits n)) (z u : Bits n) (t : ℕ) (R : Trace n) :=
  ∀ p ∈ R.paid, available v G R.state t p →
    marks n p (supportOf z) = marks n p (supportOf u)

structure Compliant (v : Sites n b) (h : Bool) (D : Bits n → Prop) (x y : Bits n)
    (G : Finset (Bits n)) (q : ℕ) (f : Bits n → Prop) (R : Bits n → Trace n) : Prop where
  start : ∀ z, D z → (R z).state 0 = supportOf x ∨ (R z).state 0 = supportOf y
  moves : ∀ z, D z → ∀ j : Fin b, (R z).state (j.val+1) = (R z).state j.val ∨
    (R z).state (j.val+1) = toggle ((R z).state j.val) (v j).val
  count : ∀ z, D z → (R z).paid.card ≤ q
  paid : ∀ z, D z → ∀ p ∈ (R z).paid, available v G (R z).state b p
  out : ∀ z, D z → available v G (R z).state b (R z).out
  decide : ∀ z, D z → ∀ u, D u → ∀ t ≤ b, agrees v G z u t (R z) →
    (R z).state t = (R u).state t
  report : ∀ z, D z → ∀ u, D u → agrees v G z u b (R z) → (R z).out = (R u).out
  win : ∀ z, D z → f z → if h then available v G (R z).state b (supportOf z)
    else (R z).out = supportOf z

def push (x : Bits n) (R : Trace n) : Trace n :=
  ⟨fun t => Nat.casesOn t (supportOf x) R.state, R.paid,R.out⟩

lemma shift {G : Finset (Bits n)} (x : Bits n) (v : Sites n (b+1)) (R : Trace n) (t : ℕ) (p : Pt) :
    available v G (push x R).state (t+1) p ↔
      available (fun j : Fin b => v j.succ) (insert (propose x (v 0)) G) R.state t p := by
  constructor
  · rintro (⟨u,hu,e⟩|⟨j,hj,e⟩)
    · exact .inl ⟨u,mem_insert_of_mem hu,e⟩
    revert hj e
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _ e
      exact .inl ⟨_,mem_insert_self ..,by rw [flip]; exact e⟩
    intro hj e
    exact .inr ⟨j,by simpa using hj,e⟩
  rintro (⟨u,hu,e⟩|⟨j,hj,e⟩)
  · rcases mem_insert.mp hu with rfl|hu
    · exact .inr ⟨0,by simp,by rw [e,flip]; rfl⟩
    exact .inl ⟨u,hu,e⟩
  exact .inr ⟨j.succ,by simpa,e⟩

/-- Padding by rejected proposals can only enlarge the hit set. The extra proposals
belong to the simulated path. -/
theorem Can.trace (A : Can .uniform h D x y G a d q W) (v : Sites n b) :
    ∃ R, Compliant v h D x y G q (fun z => W z v) R := by
  induction A with
  | @stop b D x y G a d q W p hp ok =>
    refine ⟨fun _ => ⟨fun _ => supportOf x,∅,supportOf p⟩,
      fun _ _ => .inl rfl,fun _ _ _ => .inl rfl,by simp,by simp,
      fun _ _ => .inl ⟨_,hp,rfl⟩,fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_⟩
    intro z hz w
    split
    · rename_i hit
      by_cases t : z ∈ G
      · exact .inl ⟨_,t,rfl⟩
      exact (Bool.noConfusion (hit.symm.trans (ok z hz (.inr t) v w).1))
    rename_i ret
    exact congrArg supportOf (ok z hz (.inl (by simp_all)) v w).2
  | @pay b D x y G a d q W p hp _ ih =>
    choose R c using fun u => ih u v
    let S := fun z => R (score p z) z
    let U : Bits n → Trace n := fun z => { S z with paid := insert (supportOf p) (S z).paid }
    have eq (z u t) (e : agrees v G z u t (U z)) : score p z = score p u := by
      simpa only [exact_score] using e (supportOf p) (mem_insert_self ..) (.inl ⟨p,hp,rfl⟩)
    have sub (z u t) (e : agrees v G z u t (U z)) :
        agrees v G z u t (S z) := fun _ m => e _ (mem_insert_of_mem m)
    refine ⟨U,fun z hz => (c _).start z ⟨hz,rfl⟩,fun z hz => (c _).moves z ⟨hz,rfl⟩,
      fun z hz => (card_insert_le ..).trans (Nat.succ_le_succ ((c _).count z ⟨hz,rfl⟩)),
      ?_,fun z hz => (c _).out z ⟨hz,rfl⟩,?_,?_,fun z hz => (c _).win z ⟨hz,rfl⟩⟩
    · intro z hz t m
      rcases mem_insert.mp m with rfl|a
      · exact .inl ⟨_,hp,rfl⟩
      exact (c _).paid z ⟨hz,rfl⟩ t a
    · intro z hz u hu t ht e
      have f := eq z u t e
      change (R (score p z) z).state t = (R (score p u) u).state t
      rw [← f]
      exact (c _).decide z ⟨hz,rfl⟩ u ⟨hu,f.symm⟩ t ht (sub z u t e)
    intro z hz u hu e
    have f := eq z u b e
    change (R (score p z) z).out = (R (score p u) u).out
    rw [← f]
    exact (c _).report z ⟨hz,rfl⟩ u ⟨hu,f.symm⟩ (sub z u b e)
  | take _ _ _ ih =>
    obtain ⟨R,c⟩ := ih v
    exact ⟨R,{ c with start := fun z hz => .inr ((c.start z hz).elim id id) }⟩
  | @offer b D x y G a d q W i _ ih =>
    obtain ⟨R,c⟩ := ih (v 0) (fun j => v j.succ)
    have hv : Fin.cons (v 0) (fun j : Fin b => v j.succ) = v := by
      ext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
    simp [site,hv] at c
    have e (z u t) (s : agrees v G z u (t+1) (push x (R z))) :
        agrees (fun j : Fin b => v j.succ) (insert (propose x (v 0)) G) z u t (R z) :=
      fun p hp g => s _ hp ((shift x v (R z) t p).mpr g)
    refine ⟨fun z => push x (R z),fun _ _ => .inl rfl,?_,c.count,
      fun z hz p m => (shift ..).mpr (c.paid z hz p m),
      fun z hz => (shift ..).mpr (c.out z hz),?_,?_,?_⟩
    · intro z hz j
      refine Fin.cases ?_ (fun k => c.moves z hz k) j
      exact (c.start z hz).imp_right (fun t => t.trans (flip ..))
    · intro z hz u hu t ht s
      cases t with
      | zero => rfl
      | succ t => exact c.decide z hz u hu t (by omega) (e z u t s)
    · exact fun z hz u hu s => c.report z hz u hu (e z u b s)
    intro z hz w
    have t := c.win z hz w
    split_ifs at * <;> first | exact (shift ..).mpr t | exact t

end OneMax.Local.Online
