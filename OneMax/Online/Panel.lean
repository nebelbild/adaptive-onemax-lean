import OneMax.Local.SinglePanel
import OneMax.Online.Batches

noncomputable section
namespace OneMax.Local.Online
open Finset Panels
open scoped Classical

variable {n b q a l k : ℕ} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} [NeZero n]

/-- First visits in a window generate all prefixes. Before the last window
the continuation needs only the sites and the resulting archive. -/
lemma scans (g : Draws n l k → Bits n → ℝ) (hx : x ∈ G)
    (hb : k*l ≤ b) (ha : k*n + n ≤ a)
    (zero : ∀ v, ¬(∀ i, covers (v i)) → ∀ z, g v z ≤ 0)
    (cont : ∀ v : Draws n l k, (∀ i, covers (v i)) →
      ∀ X : Fin k → Bits n, ∀ U : Finset (Bits n), G ⊆ U →
      (∀ i j, pref (order (v i)) (X i) j ∈ U) →
      ∀ t ∈ U, ∀ y, Reach h D t y U n q (b-k*l) (g v)) :
    Reach h D x y G a q b (fun z => avg fun v => g v z) := by
  induction k generalizing x y G b a with
  | zero =>
    have e := cont (fun i => Fin.elim0 i) (by simp) (fun i => Fin.elim0 i)
      G (Subset.refl _) (by simp) x hx y
    simp only [Nat.zero_mul,Nat.sub_zero] at e
    apply e.down (by omega) le_rfl
    exact fun z _ => avg_bound fun v => by rw [Subsingleton.elim v (fun i => Fin.elim0 i)]
  | succ k ih =>
    rw [Nat.succ_mul] at hb ha cont
    simp_rw [avg_cons (t := k)]
    let inv := fun i => !(x i)
    apply window (a' := k*n+n) inv _ hx (by omega) (by have := room x inv; omega)
    intro v H sub path y'
    have hv : reset (seen v) x inv ∈ H := by rw [← exposed_end]; exact path _ le_rfl
    by_cases cov : covers v
    · apply ih (fun u => g (Fin.cons v u)) hv (by omega) le_rfl
      · intro u hu z
        exact zero _ (fun ok => hu (fun i => ok i.succ)) z
      intro u hu X U inc loc t ht y''
      rw [show b-l-k*l = b-(k*l+l) by omega]
      apply cont (Fin.cons v u) (by simp [Fin.forall_fin_succ,cov,hu])
        (Fin.cons x X) U (sub.trans inc) _ t ht y''
      intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · obtain ⟨s,hs,eq⟩ := actual _ x (order_ok v cov) j
        simp only [Fin.cons_zero,eq]
        exact inc (path s hs)
      simpa only [Fin.cons_succ] using loc a j
    apply Reach.none hv
    intro z _
    exact avg_bound fun u => zero _ (fun ok => cov (ok 0)) z

/-- One simultaneous vector of scores, then a walk to the decoded point.
The final walk has zero remaining query budget. -/
lemma once (P : Plan n) (w : Tape n P.l P.j)
    (hx : x ∈ G) (hb : 7*P.T ≤ b) (hq : queries P ≤ q)
    (loc : ∀ i, probes (zeroBits n) w i ∈ G) :
    Reach h D x y G (7*n) q b
      (fun z => avg fun u : Draws n P.T 6 × Sites n P.T => flag (good P z (w,u))) := by
  simp_rw [avg_prod (α := Draws n P.T 6) (β := Sites n P.T)]
  apply scans _ hx (by omega) (by omega)
  · intro v bad z
    simp [good,bad,flag,avg_eq]
  intro v _ X U sub path t ht y'
  let p := panel P w v X
  let e := Fintype.equivFin (Index P)
  have mem (i) : p i ∈ U := by
    rcases i with i|⟨i,j⟩
    · exact sub (loc i)
    exact path i _
  have size : Fintype.card (Index P) ≤ q := by
    simpa [Index,queries] using hq
  apply Reach.readAll (fun i => p (e.symm i)) (fun i => mem _) size
  intro E _ f hf
  let ans := fun i => f (e i)
  apply Reach.down (q := 0) _ le_rfl (Nat.zero_le _) (fun _ _ => le_rfl)
  apply arrive (decode P p ans) ht (by omega)
  intro u z hz
  by_cases yes : good P z (w,v,u)
  · have he (i) : ans i = score (p i) z := by simpa [ans] using hf z hz (e i)
    exact (flag_le _).trans (flag_eq (And.intro yes.2.2.2.2 (Panels.unique P yes X ans he))).symm.le
  exact (flag_no yes).le.trans (flag_nn _)

theorem single_panel {B : Caps} (P : Plan n) (ok : Panels.fits P B q) :
    Panels.probability P ∈ guarantees n .uniform B q := by
  let f := fun (w : Tape n P.l P.j) z =>
    avg fun v : Draws n P.T 6 × Sites n P.T => flag (good P z (w,v))
  let e := fun u (z : Bits n) => avg (fun v : Rows n P.l P.j => f (pair v u) z)
  have prob : Panels.probability P = avg fun u => avg (e u) := by
    rw [avg_swap e]
    unfold Panels.probability Panels.rate
    congr 1
    funext z
    rw [avg_prod,pairs_avg]
  obtain ⟨u,hu⟩ := pick_average (fun u => avg (e u))
  have c := ok.2.1
  unfold Panels.proposals at c
  have yes : Reach B.hit (fun _ => True) (zeroBits n) (zeroBits n) {zeroBits n}
      (Panels.changes P) q B.B (e u) := by
    apply gather (a' := 7*n) u f (mem_singleton_self _) (by omega) le_rfl
    intro w U _ loc t ht y
    exact once P w ht (by omega) ok.1 loc
  obtain ⟨W,L,H⟩ := yes
  exact ⟨W,L.weaken ok.2.2.1 (fun _ _ => ok.2.2.2) le_rfl (by simp),
    prob.le.trans (hu.trans (avg_le fun z => H z trivial))⟩

end OneMax.Local.Online
