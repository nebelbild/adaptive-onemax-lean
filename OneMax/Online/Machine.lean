import OneMax.Local.Results
import OneMax.Local.Decisions

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

def site (r : Rule) (i j : Fin n) := if r = .chosen then i else j

def live (h : Bool) (G : Finset (Bits n)) (z : Bits n) := h = false ∨ z ∉ G

def cost (x y z : Bits n) : ℕ := if score y z < score x z then 1 else 0

/-- `Can` describes a plan for the targets in `D` with required successes `W`.
The registers `x`, `y` and `G` store the parent, pending child and archive.
The loss budget `d` varies with the target because distinct targets may give
the same observed scores along the path. -/
inductive Can (r : Rule) (h : Bool) :
    {b : ℕ} → (Bits n → Prop) → Bits n → Bits n → Finset (Bits n) →
      ℕ → (Bits n → ℕ) → ℕ → (Bits n → Sites n b → Prop) → Prop where
  | stop {b D x y G a d q} {W : Bits n → Sites n b → Prop}
      (p : Bits n) (mem : p ∈ G)
      (ok : ∀ z, D z → live h G z → ∀ v, W z v → h = false ∧ p = z) :
      Can r h D x y G a d q W
  | pay {b D x y G a d q} {W : Bits n → Sites n b → Prop}
      (p : Bits n) (mem : p ∈ G)
      (next : ∀ u : ℤ, Can r h (fun z => D z ∧ score p z = u) x y G a d q W) :
      Can r h D x y G a d (q+1) W
  | take {b D x y G a d q} {W : Bits n → Sites n b → Prop}
      (ne : x ≠ y)
      (ok : ∀ z, D z → live h G z → cost x y z ≤ d z)
      (next : Can r h D y y G a (fun z => d z - cost x y z) q W) :
      Can r h D x y G (a+1) d q W
  | offer {b D x y G a d q} {W : Bits n → Sites n (b+1) → Prop}
      (i : Fin n)
      (next : ∀ j : Fin n, Can r h D x (propose x (site r i j))
        (insert (propose x (site r i j)) G) a d q (fun z v => W z (Fin.cons j v))) :
      Can r h D x y G a d q W

def Plays (r : Rule) (B : Caps) (q : ℕ) (W : Bits n → Sites n B.B → Prop) :=
  Can r B.hit (fun _ => True) (zeroBits n) (zeroBits n) {zeroBits n}
    B.P (fun _ => B.w) q W

def rate (W : Bits n → Sites n b → Prop) := avg fun z => avg fun v => flag (W z v)

def guarantees (n : ℕ) (r : Rule) (B : Caps) (q : ℕ) : Set ℝ :=
  {p | ∃ W : Bits n → Sites n B.B → Prop, Plays r B q W ∧ p ≤ rate W}

lemma Can.weaken (A : Can r h D x y G a d q W)
    {a' q' : ℕ} {d' : Bits n → ℕ} {V : Bits n → Sites n b → Prop}
    (ha : a ≤ a') (hd : ∀ z, D z → d z ≤ d' z) (hq : q ≤ q')
    (hw : ∀ z, D z → ∀ v, V z v → W z v) :
    Can r h D x y G a' d' q' V := by
  induction A generalizing a' q' d' with
  | stop p hp ok => exact .stop p hp fun z hz l v t => ok z hz l v (hw z hz v t)
  | pay p hp _ ih =>
    cases q' with
    | zero => omega
    | succ k =>
      exact .pay p hp fun u =>
        ih u ha (fun z hz => hd z hz.1) (by omega) (fun z hz => hw z hz.1)
  | take ne ok _ ih =>
    cases a' with
    | zero => omega
    | succ k =>
      exact .take ne (fun z hz l => (ok z hz l).trans (hd z hz))
        (ih (by omega) (fun z hz => Nat.sub_le_sub_right (hd z hz) _) hq hw)
  | offer i _ ih =>
    exact .offer i fun j => ih j ha hd hq fun z hz v => hw z hz (Fin.cons j v)

end OneMax.Local.Online
