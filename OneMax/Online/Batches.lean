import OneMax.Online.Repair

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

variable {j l : ℕ} [NeZero n]

abbrev Rows (n l j : ℕ) := Fin j → Sites n l
def pair (v : Rows n l j) (u : Fin j → Bits n) : Tape n l j := fun i => (v i,u i)

lemma gather (u : Fin j → Bits n) (g : Tape n l j → Bits n → ℝ) (hx : x ∈ G)
    (hb : j*l ≤ b) {a' : ℕ} (ha : j*l + a' ≤ a)
    (k : ∀ w : Tape n l j, ∀ T : Finset (Bits n),
      G ⊆ T → (∀ i, probes x w i ∈ T) → ∀ t ∈ T, ∀ y, Reach h D t y T a' q (b-j*l) (g w)) :
    Reach h D x y G a q b (fun z => avg fun v : Rows n l j => g (pair v u) z) := by
  induction j generalizing x y G b a with
  | zero =>
    have e := k (fun i => Fin.elim0 i) G (Subset.refl _) (by simp) x hx y
    simp only [Nat.zero_mul,Nat.sub_zero] at e
    apply e.down (by omega) le_rfl
    exact fun z _ => avg_bound fun v => by rw [Subsingleton.elim (pair v u) (fun i => Fin.elim0 i)]
  | succ j ih =>
    rw [Nat.succ_mul] at ha hb k
    simp_rw [avg_cons (t := j)]
    apply window (a' := j*l+a') (u 0) _ hx (by omega) (by omega)
    intro v T sub got t
    have ht : reset (seen v) x (u 0) ∈ T := by rw [← exposed_end]; exact got _ le_rfl
    -- Preserve the endpoint just obtained throughout the remaining probes.
    have e0 (p : Sites n l) (s : Rows n l j) : pair (Fin.cons p s) u =
        Fin.cons (p,u 0) (pair s (fun i => u i.succ)) := by
      funext i; refine Fin.cases ?_ (fun t => ?_) i <;> simp [pair]
    simp_rw [e0]
    apply ih (fun i => u i.succ) (fun w => g (Fin.cons (v,u 0) w)) ht (by omega) le_rfl
    intro w U sub' loc p hp y'
    rw [show b-l-j*l = b-(j*l+l) by omega]
    apply k _ U (sub.trans sub') _ p hp y'
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [probes,step] using sub' ht
    simpa [probes,step] using loc j

omit [NeZero n] in
lemma pairs_avg (f : Tape n l j → ℝ) :
    avg f = avg (fun u => avg (fun v => f (pair v u))) := by
  let e : ((Fin j → Bits n) × Rows n l j) ≃ Tape n l j :=
    ⟨fun p => pair p.2 p.1,fun t => (fun i => (t i).2,fun i => (t i).1),
      fun _ => rfl,fun _ => rfl⟩
  trans avg (fun p => f (e p))
  · unfold avg
    rw [e.sum_comp, Fintype.card_congr e]
  exact avg_prod (fun p => f (e p))

omit [NeZero n] in
lemma pick_average {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ∃ i, avg f ≤ f i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  exact ⟨i,avg_bound fun j => hi j (mem_univ _)⟩

theorem batches {B : Caps} (P : Plan n) (ok : P.fits B q) :
    P.probability ∈ guarantees n .uniform B q := by
  let f := fun (w : Tape n P.l P.j) z =>
    avg fun v : Windows n P.T => flag (P.wins z (w,v))
  let e := fun u (z : Bits n) => avg (fun v : Rows n P.l P.j => f (pair v u) z)
  have prob : P.probability = avg fun u => avg (e u) := by
    rw [avg_swap e]
    unfold Plan.probability Plan.rate
    congr 1
    funext z
    rw [avg_prod,pairs_avg]
  obtain ⟨u,hu⟩ := pick_average (fun u => avg (e u))
  have c := ok.2.1
  unfold Plan.calls at c
  have yes : Reach B.hit (fun _ => True) (zeroBits n) (zeroBits n) {zeroBits n}
      P.changes q B.B (e u) := by
    apply gather (a' := 3*n) u f (mem_singleton_self _) (by omega) le_rfl
    intro w U _ loc t ht y
    exact repair P w ht (by omega) ok.1 loc
  obtain ⟨W,L,H⟩ := yes
  exact ⟨W,L.weaken ok.2.2.1 (fun _ _ => ok.2.2.2) le_rfl (by simp),
    prob.le.trans (hu.trans (avg_le fun z => H z trivial))⟩

end OneMax.Local.Online
