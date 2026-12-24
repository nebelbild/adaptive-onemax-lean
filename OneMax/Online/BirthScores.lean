import OneMax.Online.Panel

noncomputable section
namespace OneMax.Local.Panels
open Finset
open scoped Classical

variable {n l j : ℕ}

def toss (x : Bits n) (i : Fin n) (b : Bool) := if b then propose x i else x

/-- The acceptance tape is sampled before any sites arrive. -/
def walk : {l : ℕ} → Bits n → Sites n l → Bits l → Bits n
  | 0, x, _, _ => x
  | _+1, x, v, u => walk (toss x (v 0) (u 0)) (fun i => v i.succ) (fun i => u i.succ)

/-- Either reuse the preceding endpoint or score the last accepted child
at its birth. Its index depends only on the preselected acceptance coins. -/
theorem endpoint (u : Bits l) :
    ((∀ i, u i = false) ∧ ∀ v : Sites n l, ∀ x, walk x v u = x) ∨
    ∃ i : Fin l, u i = true ∧ (∀ k, i < k → u k = false) ∧
      ∀ x, ∀ v v' : Sites n l, (∀ k, k ≤ i → v k = v' k) →
        walk x v u = walk x v' u := by
  induction l with
  | zero => exact .inl ⟨by simp,fun _ _ => rfl⟩
  | succ l ih =>
    let t : Bits l := fun i => u i.succ
    rcases ih t with ⟨h,stay⟩|⟨i,hi,after,eq⟩
    · cases h0 : u 0
      · left; refine ⟨by simpa only [Fin.forall_fin_succ] using And.intro h0 h,?_⟩
        intro v x
        rw [walk,stay,h0]; rfl
      right
      refine ⟨0,h0,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun k _ => h k) i
        simp
      intro x v v' e
      rw [walk,walk,stay,stay,e 0 (Fin.zero_le _)]
    refine .inr ⟨i.succ,hi,?_,?_⟩
    · intro k
      refine Fin.cases ?_ (fun k hk => after k (Fin.succ_lt_succ_iff.mp hk)) k
      simp
    intro x v v' e
    rw [walk,walk,e 0 (Fin.zero_le _)]
    exact eq _ _ _ (fun j hj => e j.succ (Nat.succ_le_succ hj))

private def switch (x : Bits n) (i : Fin n) (p : Bool × Bits n) : Bool × Bits n :=
  (decide (p.2 i ≠ x i), Function.update p.2 i (toss x i p.1 i))

private lemma twice (x : Bits n) (i : Fin n) : Function.Involutive (switch x i) := by
  rintro ⟨b,u⟩
  apply Prod.ext
  · cases b <;> simp [switch,toss,propose]
  funext j
  by_cases h : j = i
  · subst j; cases hx : x i <;> cases hu : u i <;> simp [switch,toss,propose,hx,hu]
  simp [switch,h]

lemma average_step (x : Bits n) (i : Fin n) (S : Finset (Fin n)) (F : Bits n → ℝ) :
    (avg fun b => avg fun u => F (reset S (toss x i b) u)) =
    avg fun u => F (reset (insert i S) x u) := by
  have h : ∃ e : Equiv.Perm (Bool × Bits n),
      ∀ q, reset S (toss x i q.1) q.2 = reset (insert i S) x (e q).2 := by
    by_cases hi : i ∈ S
    · refine ⟨Equiv.refl _,?_⟩
      intro q; funext j
      by_cases he : j = i
      · subst j; simp [reset,hi]
      cases hq : q.1 <;> simp [reset,he,toss,propose]
    refine ⟨(twice x i).toPerm,?_⟩
    intro q; funext j
    change reset S (toss x i q.1) q.2 j = reset (insert i S) x (switch x i q).2 j
    by_cases he : j = i
    · subst j; simp [reset,hi,switch]
    cases hq : q.1 <;> simp [reset,he,toss,propose,switch]
  obtain ⟨e,he⟩ := h
  let g (p : Bool × Bits n) := F (reset (insert i S) x p.2)
  calc
    _ = avg (fun p => g (e p)) := by
      rw [avg_prod]
      exact congrArg avg (funext fun b => congrArg avg (funext fun u => congrArg F (he (b,u))))
    _ = avg g := by unfold avg; rw [Equiv.sum_comp e g]
    _ = _ := by simp [avg_prod,g,avg_eq]

/-- Conditional on every site, the endpoint has the same law as replacing
the seen coordinates by fresh independent bits. -/
theorem endpoint_law (x : Bits n) (v : Sites n l) (F : Bits n → ℝ) :
    (avg fun u => F (walk x v u)) = avg fun m => F (reset (seen v) x m) := by
  induction l generalizing x with
  | zero =>
    have he (m : Bits n) : reset (seen v) x m = x := by ext; simp [reset,seen]
    simp only [walk,he,avg_eq]
  | succ l ih =>
    let w : Sites n l := fun i => v i.succ
    have eq : seen v = insert (v 0) (seen w) := by
      conv => lhs; rw [show v = Fin.cons (v 0) w by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [w]]
      exact seen_cons ..
    rw [avg_cons,eq]
    simp only [walk,Fin.cons_zero,Fin.cons_succ,ih]
    exact average_step x (v 0) (seen w) F

def points : {j : ℕ} → Bits n → Online.Rows n l j → (Fin j → Bits l) → Fin j → Bits n
  | 0, _, _, _ => Fin.elim0
  | _+1, x, v, u =>
    let y := walk x (v 0) (u 0)
    Fin.cons y (points y (fun i => v i.succ) (fun i => u i.succ))

/-- For a fixed site sequence, acceptance coins and fresh bit masks induce
    the same joint distribution on the sequence of interval endpoints. -/
theorem vector_law (v : Online.Rows n l j) (x : Bits n) (F : (Fin j → Bits n) → ℝ) :
    (avg fun u => F (points x v u)) =
      avg fun m => F (probes x (Online.pair v m)) := by
  induction j generalizing x with
  | zero => simp [points,probes,avg_eq]
  | succ j ih =>
    let tail : Online.Rows n l j := fun i => v i.succ
    let g := fun y : Bits n => avg fun m : Fin j → Bits n =>
      F (Fin.cons y (probes y (Online.pair tail m)))
    calc
      _ = avg (fun u => g (walk x (v 0) u)) := by
        rw [avg_cons]
        congr 1; funext u
        simp only [points,Fin.cons_zero,Fin.cons_succ]
        exact ih tail _ (fun r => F (Fin.cons _ r))
      _ = _ := by
        rw [endpoint_law,avg_cons (t := j) (α := Bits n)]
        simp only [probes,Online.pair,step,Fin.cons_zero,Fin.cons_succ,g,tail]
        rfl

/-- The first visit that brings the distinct-site count to `min k n`
    produces the endpoint of the corresponding prefix. -/
theorem block_arrival [NeZero n] (v : Sites n l) (h : covers v) (x : Bits n)
    (k : ℕ) (hk : 0 < k) :
    ∃ j : Fin l, v j ∉ exposed v j.val ∧
      (exposed v (j.val+1)).card = min k n ∧
      pref (order v) x k = propose (reset (exposed v j.val) x (fun i => !(x i))) (v j) := by
  obtain ⟨t,ht,cond⟩ := order_ok v h k
  let e := order v
  have size : (exposed v t).card = min k n := by
    let r := fun i : Fin n => (e.symm i).val
    have inj : Function.Injective r := fun _ _ he => e.symm.injective (Fin.ext he)
    have eq : (exposed v t).image r = range (min k n) := by
      ext i
      rw [mem_range,lt_min_iff,mem_image]
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨(cond a).mpr (mem_filter.mp ha).2,(e.symm a).isLt⟩
      rintro ⟨h₁,h₂⟩
      refine ⟨e ⟨i,h₂⟩,mem_filter.mpr ⟨mem_univ _,(cond _).mp ?_⟩,by simp [r]⟩
      simpa [e] using h₁
    rw [← card_image_of_injective _ inj,eq,card_range]
  have pos : 0 < (exposed v t).card := by rw [size]; exact lt_min hk (NeZero.pos _)
  let I := (range (l+1)).filter fun a => exposed v a = exposed v t
  have ne : I.Nonempty := ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩⟩
  obtain ⟨le,eq⟩ := mem_filter.mp (min'_mem I ne)
  have nz : 0 < I.min' ne := by
    by_contra! hz
    have emp : exposed v t = ∅ := by rw [← eq,show I.min' ne = 0 by omega]; simp [exposed]
    simp [emp] at pos
  have last := mem_range.mp le
  let j : Fin l := ⟨I.min' ne - 1,by omega⟩
  have next : I.min' ne = j.val+1 := by unfold j; dsimp; omega
  rw [next] at eq
  have fresh : v j ∉ exposed v j.val := by
    intro inside
    rw [exposed_step,insert_eq_of_mem inside] at eq
    have lo := min'_le I j.val (mem_filter.mpr ⟨mem_range.mpr (by omega),eq⟩)
    omega
  refine ⟨j,fresh,by rw [eq,size],?_⟩
  let inv := fun i => !(x i)
  have atEnd : pref (order v) x k = reset (exposed v t) x inv := by
    funext i; simp [pref,reset,exposed,inv,cond]
  have eqPropose := (run_window v x inv).2.2.1 j
  dsimp only at eqPropose
  rw [atEnd,← eq,eqPropose]
  simp [reset,fresh,inv]

/-- A distant competitor gives the same scores at all interval endpoints. -/
def apart (P : Plan n) (z : Bits n) (p : Fin P.j → Bits n) :=
  ∃ y ∈ P.C, P.s ≤ dist z y ∧ (fun i => score (p i) z) = (fun i => score (p i) y)

/-- For each target, the coin and mask constructions have the same
    probability of satisfying the decoding and coverage conditions. -/
theorem coin_rate (P : Plan n) (z : Bits n) :
    (avg fun v : Online.Rows n P.l P.j =>
      avg fun u : Fin P.j → Bits P.l =>
      avg fun w : Draws n P.T 6 × Sites n P.T =>
        flag (z ∈ P.C ∧ ¬apart P z (points (zeroBits n) v u) ∧
          (∀ i, covers (w.1 i)) ∧ ¬near P.s P.K w.1 ∧ covers w.2)) = rate P z := by
  let F (p : Fin P.j → Bits n) := avg fun w : Draws n P.T 6 × Sites n P.T =>
    flag (z ∈ P.C ∧ ¬apart P z p ∧ (∀ i, covers (w.1 i)) ∧ ¬near P.s P.K w.1 ∧ covers w.2)
  change (avg fun v => avg fun u => F (points (zeroBits n) v u)) = _
  simp_rw [vector_law]
  unfold rate
  rw [avg_swap,avg_prod,Online.pairs_avg]
  simp only [F,apart,probes_pay,good,bad]

lemma recording_budget (P : Plan n) :
    1 + P.j + 6*P.N ≤ queries P := by unfold queries; omega

end OneMax.Local.Panels
