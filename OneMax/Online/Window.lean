import OneMax.Online.Chance

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

variable {l : ℕ}

lemma one_visit (i : Fin n) (v : Sites n l) (t : ℕ) (x u : Bits n) :
    reset (exposed (Fin.cons i v) (t+1)) x u =
      reset (exposed v t) (Function.update x i (u i)) u := by
  have e : exposed (Fin.cons i v) (t+1) = insert i (exposed v t) := by
    ext j
    simp only [exposed, mem_filter,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨k,hk,rfl⟩
      revert hk
      refine Fin.cases ?_ (fun m => ?_) k
      · simp
      intro hm
      right; exact ⟨m,by simpa using hm,by simp⟩
    rintro (rfl|⟨k,hk,rfl⟩)
    · exact ⟨0,by simp,by simp⟩
    exact ⟨k.succ,by simpa,by simp⟩
  rw [e]
  funext j
  by_cases hj : j = i
  · subst j; simp [reset]
  simp [reset,hj]

lemma window [NeZero n] (u : Bits n) (g : Sites n l → Bits n → ℝ)
    {a' : ℕ} (hx : x ∈ G) (hb : l ≤ b) (ha : min l (dist x u) + a' ≤ a)
    (k : ∀ v : Sites n l, ∀ T : Finset (Bits n), G ⊆ T →
      (∀ t ≤ l, reset (exposed v t) x u ∈ T) →
      ∀ y, Reach h D (reset (seen v) x u) y T a' q (b-l) (g v)) :
    Reach h D x y G a q b (fun z => avg fun v => g v z) := by
  induction l generalizing b a x y G with
  | zero =>
    let v : Sites n 0 := Fin.elim0
    have k' := k v G (Subset.refl _) (by
      intro t _; simpa [reset,exposed,show t = 0 by omega,funext_iff] using hx) y
    have e : reset (seen v) x u = x := by ext; simp [seen,reset]
    rw [e,Nat.sub_zero] at k'
    apply k'.down (by omega) le_rfl
    exact fun z _ => avg_bound fun w => by rw [Subsingleton.elim w v]
  | succ l ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_sub_succ_eq_sub] at k
      simp_rw [avg_cons (t := l)]
      apply Reach.draw
      intro i
      let p := propose x i
      let H := insert p G
      let f := Function.update x i (u i)
      have hf : f ∈ H := by
        by_cases hi : x i = u i
        · simp [H,f,← hi,hx]
        have e : u i = !(x i) := by
          cases au : u i <;> cases cx : x i <;> simp_all
        exact mem_insert.mpr (.inl (by unfold f; rw [e]; rfl))
      have tail (a0 : ℕ) (y0) (bound : min l (dist f u) + a' ≤ a0) :
          Reach h D f y0 H a0 q b (fun z => avg fun v : Sites n l => g (Fin.cons i v) z) := by
        apply ih (fun v => g (Fin.cons i v)) hf (by omega) bound
        intro v T sub got y'
        have e : reset (seen (Fin.cons i v)) x u = reset (seen v) f u := by
          rw [← exposed_end,one_visit,exposed_end]
        rw [← e]
        apply k _ T ((subset_insert ..).trans sub) _ y'
        intro t ht
        cases t with
        | zero =>
          rw [show reset (exposed (Fin.cons i v) 0) x u = x from (run_window _ _ _).1]
          exact sub (mem_insert_of_mem hx)
        | succ t => rw [one_visit]; exact got _ (by omega)
      by_cases hi : x i = u i
      · have eq : f = x := by simp [f,← hi]
        simpa only [eq] using tail a p (by rw [eq]; omega)
      have change : dist f u + 1 = dist x u := by
        unfold dist
        rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => if x j = u j then 0
          else 1) (mem_univ i)]
        have e : (∑ j ∈ univ.erase i, if f j = u j then 0 else 1 : ℕ) =
            ∑ j ∈ univ.erase i, if x j = u j then 0 else 1 :=
          sum_congr rfl fun j hj => by simp [f,(mem_erase.mp hj).1]
        rw [e]
        simp [f,hi,add_comm]
      have e : u i = !(x i) := by
        cases au : u i <;> cases cx : x i <;> simp_all
      have eq : f = p := by unfold f; rw [e]; rfl
      cases a with
      | zero => omega
      | succ a =>
        apply Reach.take (by intro e; have := propose_one x i; rw [← e,self] at this; omega)
        simpa only [eq] using tail a p (by omega)

end OneMax.Local.Online
