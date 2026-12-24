import OneMax.Online.Program

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

/-- One step of a controller with private state `M`. -/
inductive Command (n : ℕ) (M : Type) where
  | stop (p : Bits n)
  | pay (p : Bits n) (next : ℤ → M)
  | take (next : M)
  | offer (i : Fin n) (next : Fin n → M)

variable {M : Type}

/-- At depth `b + a + q` the budgets force termination. The fallback `take`
makes an attempt to continue past that depth fail the legality check. -/
def expand (f : M → Command n M) (k : ℕ) : M → Program n :=
  Nat.rec (motive := fun _ => M → Program n)
    (fun u => match f u with
      | .stop p => .stop p
      | _ => .take (.stop (zeroBits n)))
    (fun _ loop u => match f u with
      | .stop p => .stop p
      | .pay p next => .pay p (loop ∘ next)
      | .take next => .take (loop next)
      | .offer i next => .offer i (loop ∘ next)) k

def inspect (p : Program n) : Command n (Program n) :=
  Program.casesOn p Command.stop Command.pay Command.take Command.offer

lemma fold_unfold (k : ℕ) (p : Program n) : expand inspect (k+1) p =
    (match inspect p with
      | .stop t => .stop t
      | .pay t next => .pay t (expand inspect k ∘ next)
      | .take next => .take (expand inspect k next)
      | .offer i next => .offer i (expand inspect k ∘ next)) := by
  cases p <;> rfl

/-- With sufficient fuel, unfolding further preserves success, failure and budget
violations. -/
theorem stable (f : M → Command n M) (u : M) (z : Bits n) (v : Sites n b)
    (loss k j : ℕ) (enough : b+a+q ≤ k) (more : k ≤ j) :
    Program.outcome r h z (expand f k u) x y G a loss q v =
      Program.outcome r h z (expand f j u) x y G a loss q v := by
  induction k generalizing u b x y G a loss q j with
  | zero =>
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    obtain rfl : q = 0 := by omega
    cases j with
    | zero => rfl
    | succ j => cases e : f u <;> simp [expand,e,Program.outcome]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have cut : k ≤ j := by omega
      cases e : f u with
      | stop p => simp [expand,e]
      | pay p next =>
        cases q with
        | zero => simp [expand,e,Program.outcome]
        | succ q =>
          have t := ih (next (score p z)) v (x := x) (y := y) (G := G)
            (a := a) (q := q) loss j (by omega) cut
          simpa [expand,e,Program.outcome] using congrArg
            (fun s => if live h G z then if p ∈ G then s else none else some true) t
      | take next =>
        cases a with
        | zero => simp [expand,e,Program.outcome]
        | succ a =>
          have t := ih next v (x := y) (y := y) (G := G) (a := a) (q := q)
            (loss - cost x y z) j (by omega) cut
          simpa [expand,e,Program.outcome] using congrArg
            (fun s => if live h G z then if x ≠ y ∧ cost x y z ≤ loss then s
              else none else some true) t
      | offer i next =>
        cases b with
        | zero => simp [expand,e,Program.outcome]
        | succ b =>
          let p := propose x (site r i (v 0))
          have t := ih (next (v 0)) (fun j : Fin b => v j.succ)
            (x := x) (y := p) (G := insert p G) (a := a) (q := q) loss j (by omega) cut
          simpa [expand,e,Program.outcome,p] using congrArg
            (fun s => if live h G z then s else some true) t

theorem rebuild (p : Program n) (z : Bits n) (v : Sites n b) (loss k : ℕ) (bound : b+a+q ≤ k) :
    Program.outcome r h z (expand inspect k p) x y G a loss q v =
      Program.outcome r h z p x y G a loss q v := by
  induction p generalizing b a q x y G loss k with
  | stop p =>
    rw [stable inspect _ _ _ _ k (k+1) bound (by omega)]
    rfl
  | pay p next ih =>
    rw [stable inspect _ _ _ _ k (k+1) bound (by omega)]
    cases q with
    | zero => simp [expand,inspect,Program.outcome]
    | succ q =>
      have t := ih (score p z) v (x := x) (y := y) (G := G)
        (a := a) (q := q) loss k (by omega)
      simpa [expand,inspect,Program.outcome] using congrArg
        (fun s => if live h G z then if p ∈ G then s else none else some true) t
  | take next ih =>
    rw [stable inspect _ _ _ _ k (k+1) bound (by omega)]
    cases a with
    | zero => simp [expand,inspect,Program.outcome]
    | succ a =>
      have t := ih v (x := y) (y := y) (G := G) (a := a) (q := q)
        (loss - cost x y z) k (by omega)
      simpa [expand,inspect,Program.outcome] using congrArg
        (fun s => if live h G z then if x ≠ y ∧ cost x y z ≤ loss then s
          else none else some true) t
  | offer i next ih =>
    rw [stable inspect _ _ _ _ k (k+1) bound (by omega)]
    cases b with
    | zero => simp [expand,inspect,Program.outcome]
    | succ b =>
      let p := propose x (site r i (v 0))
      have t := ih (v 0) (fun j : Fin b => v j.succ)
        (x := x) (y := p) (G := insert p G) (a := a) (q := q) loss k (by omega)
      simpa [expand,inspect,Program.outcome,p] using congrArg
        (fun s => if live h G z then s else some true) t

theorem with_memory [NeZero n] {B : Caps} {W : Bits n → Sites n B.B → Prop} :
    Plays r B q W ↔ ∃ (M : Type) (f : M → Command n M) (u : M),
      ∀ k ≥ B.B + B.P + q, Legal r B q (expand f k u) ∧
        ∀ z v, W z v → succeeds r B q (expand f k u) z v := by
  rw [correspondence]
  constructor
  · rintro ⟨p,hp,s⟩
    refine ⟨Program n,inspect,p,fun k hk => ?_⟩
    have e : run r B q (expand inspect k p) = run r B q p :=
      funext fun z => funext fun v => rebuild p z v _ _ hk
    simpa only [Legal,succeeds,e] using And.intro hp s
  rintro ⟨M,f,u,H⟩
  exact ⟨_,H _ le_rfl⟩

end OneMax.Local.Online
