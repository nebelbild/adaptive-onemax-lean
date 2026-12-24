import OneMax.Local.Pay
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical
variable {n l : ℕ}

/-- Sites observed through time t. -/
def exposed (v : Sites n l) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ∃ j : Fin l, j.val < t ∧ v j = i

lemma exposed_end (v : Sites n l) : exposed v l = seen v := by
  ext i
  simp [exposed,seen]

lemma exposed_step (v : Sites n l) (j : Fin l) :
    exposed v (j.val+1) = insert (v j) (exposed v j.val) := by
  ext i
  simp only [exposed,mem_filter,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨k,hk,rfl⟩
    by_cases he : k = j
    · exact Or.inl (congrArg v he)
    exact Or.inr ⟨k,by omega,rfl⟩
  rintro (rfl|⟨k,hk,he⟩)
  · exact ⟨j,by omega,rfl⟩
  exact ⟨k,by omega,he⟩

def propose (x : Bits n) (i : Fin n) := Function.update x i (!(x i))

lemma propose_one (x : Bits n) (i : Fin n) : dist (propose x i) x = 1 := by
  unfold dist
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [propose]
  intro j _ hj
  simp [propose,hj]

/-- Accept a flip exactly when the site's current bit differs from the requested bit.
The change count telescopes for any set of visited sites. -/
theorem run_window (v : Sites n l) (x u : Bits n) :
    let p := fun t => reset (exposed v t) x u
    p 0 = x ∧ p l = reset (seen v) x u ∧
    (∀ j : Fin l, p (j.val+1) = if p j.val (v j) = u (v j) then p j.val
      else propose (p j.val) (v j)) ∧
    let a := (univ.filter fun j : Fin l => p (j.val+1) ≠ p j.val).card
    a ≤ l ∧ a ≤ n := by
  intro p
  have init : p 0 = x := by ext; simp [p,reset,exposed]
  have next (j : Fin l) : p (j.val+1) = Function.update (p j.val) (v j) (u (v j)) := by
    funext i
    by_cases hi : i = v j
    · subst i; rw [Function.update_self]; simp [p,reset,exposed_step]
    simp [p,reset,exposed_step,hi]
  refine ⟨init,by simp [p,exposed_end],?_,?_,?_⟩
  · intro j
    rw [next]
    split
    · rename_i h
      rw [← h,Function.update_eq_self]
    rename_i h
    unfold propose
    have he : u (v j) = !(p j.val (v j)) := by
      cases hx : p j.val (v j) <;> cases hu : u (v j) <;> simp_all
    rw [he]
  · exact (card_filter_le ..).trans_eq (Fintype.card_fin l)
  let A := univ.filter fun j : Fin l => p (j.val+1) ≠ p j.val
  have first (j : Fin l) (hj : j ∈ A) : v j ∉ exposed v j.val := by
    intro he
    have h : p j.val (v j) = u (v j) := if_pos he
    exact (mem_filter.mp hj).2 (by rw [next,← h,Function.update_eq_self])
  have le (i j : Fin l) (hj : j ∈ A) (he : v i = v j) : j ≤ i :=
    le_of_not_gt (fun h => first j hj (mem_filter.mpr ⟨mem_univ _,i,h,he⟩))
  have inj : Set.InjOn v A := fun i hi j hj he => (le j i hi he.symm).antisymm (le i j hj he)
  exact (card_image_of_injOn inj).ge.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))

end OneMax.Local
