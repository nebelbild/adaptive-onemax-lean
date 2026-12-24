import OneMax.Local.WindowPath
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n l j K N s : ℕ}

/-- Repair depends on the paid entries of the score vector. -/
def finish (e : Equiv.Perm (Fin n)) (x : Bits n) (K s : ℕ) (g : Fin (N+1) → ℤ)
    (d : Fin (2*(s*K)) → ℤ) : Bits n :=
  let f := extra e s K g
  let b := fun t => if h : ∃ i, f i = t then d h.choose else 0
  refineAt e x K s g b

lemma restore (e : Equiv.Perm (Fin n)) (x : Bits n) (g : Fin (N+1) → ℤ) (a : ℕ → ℤ) :
    finish e x K s g (fun i => a (extra e s K g i)) = refineAt e x K s g a := by
  unfold finish
  apply same_repair
  intro i
  have h : ∃ j, extra e s K g j = extra e s K g i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg a h.choose_spec

def endOf (w : Tape n l j) : Bits n :=
  if h : 0 < j then probes (zeroBits n) w ⟨j-1,by omega⟩ else zeroBits n

def edits (v : Sites n l) (x u : Bits n) :=
  (univ.filter fun i : Fin l =>
    reset (exposed v (i.val+1)) x u ≠ reset (exposed v i.val) x u).card

lemma edits_le (v : Sites n l) (x u : Bits n) :
    edits v x u ≤ l ∧ edits v x u ≤ n := (run_window v x u).2.2.2

def before (w : Tape n l j) (i : Fin j) : Bits n :=
  if h : 0 < i.val then probes (zeroBits n) w ⟨i.val-1,by omega⟩ else zeroBits n

lemma consecutive (x : Bits n) (w : Tape n l j) (i : Fin j) :
    probes x w i = step (if h : 0 < i.val then probes x w ⟨i.val-1,by omega⟩ else x) (w i) := by
  induction j generalizing x with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [probes]
    let v := fun i : Fin j => w i.succ
    have recur := ih (step x (w 0)) v k
    rw [probes,Fin.cons_succ,dif_pos (by simp)]
    refine recur.trans ?_
    congr 1
    cases j with
    | zero => exact Fin.elim0 k
    | succ j =>
      refine Fin.cases ?_ (fun m => ?_) k
      · simp
      simp [v]
      let y := step x (w 0)
      change (probes y v) m.castSucc = Fin.cons (α := fun _ => Bits n) y (probes y v) m.castSucc.succ
      rw [Fin.cons_succ]

namespace Plan
variable (P : Plan n) (z : Bits n) (w : P.Input)

/-- The second sweep heads for the complement of its own start. If either sweep
misses a site, the parent stays fixed during refinement. -/
def start := reset (seen w.2.1) (endOf w.1)
  (guess P.C w.1 (fun i => score (probes (zeroBits n) w.1 i) z))

def flipped := reset (seen w.2.2.1) (P.start z w) (fun i => !(P.start z w i))

def destination : Bits n :=
  if covers w.2.1 ∧ covers w.2.2.1 then
    let e := order w.2.2.1
    let x := P.start z w
    let g := coarse e x P.K P.N z
    finish e x P.K P.s g (fun i => score (pref e x (extra e P.s P.K g i)) z)
  else P.flipped z w

def reply := reset (seen w.2.2.2) (P.flipped z w) (P.destination z w)

theorem paid (hc : covers w.2.2.1) (k : ℕ) : ∃ t ≤ P.T,
    pref (order w.2.2.1) (P.start z w) k =
      reset (exposed w.2.2.1 t) (P.start z w) (fun i => !(P.start z w i)) := by
  simpa [exposed] using actual _ (P.start z w) (order_ok _ hc) k

theorem wins_reply (h : P.wins z w) : P.reply z w = z := by
  obtain ⟨h₁,h₂,h₃,hz⟩ := h
  rw [reply,settles h₃,destination,if_pos ⟨h₁,h₂⟩]
  have he : P.start z w = guess P.C w.1 (readings z (zeroBits n) w.1) := by
    rw [start,settles h₁,probes_pay]
  simp only [he]
  unfold repaired at hz
  exact (restore _ _ _ (fun t => score (pref _ _ t) z)).trans hz

def bill :=
  (∑ i, edits (w.1 i).1 (before w.1 i) (w.1 i).2) +
  edits w.2.1 (endOf w.1) (guess P.C w.1 (readings z (zeroBits n) w.1)) +
  edits w.2.2.1 (P.start z w) (fun i => !(P.start z w i)) +
  edits w.2.2.2 (P.flipped z w) (P.destination z w)

/-- Each loss consumes one parent change. -/
theorem all_paths {B : Caps} {q : ℕ} (h : P.fits B q) :
    P.j*P.l+3*P.T ≤ B.B ∧ P.j+(P.N+1)+2*(P.s*P.K) ≤ q ∧
    P.bill z w ≤ B.P ∧ P.bill z w ≤ B.w := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    (edits_le (w.1 i).1 (before w.1 i) (w.1 i).2).1)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
  have v : P.bill z w ≤ P.changes := by
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a
      (edits_le ..).2) (edits_le ..).2) (edits_le ..).2).trans
    unfold changes
    omega
  exact ⟨h.2.1,h.1,v.trans h.2.2.1,v.trans h.2.2.2⟩

end Plan
end OneMax.Local
