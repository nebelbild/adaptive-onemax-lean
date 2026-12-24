import OneMax.Local.Separate

noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical

variable {n l : ℕ}

lemma missed [NeZero n] (i : Fin n) :
    avg (fun v : Sites n l => flag (i ∉ seen v)) ≤ exp (-(l:ℝ)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  induction l with
  | zero =>
    apply avg_bound
    intro v; simpa using flag_le (i ∉ seen v)
  | succ l ih =>
    have f (x : Fin n) (v : Sites n l) : flag (i ∉ insert x (seen v)) =
        (if i = x then (0:ℝ) else 1) * flag (i ∉ seen v) := by
      by_cases h : i = x <;> simp [flag,h]
    rw [avg_cons]
    simp_rw [seen_cons, f, avg_scale]
    let g x := if i = x then (0:ℝ) else 1
    have hg : avg g = 1 - 1/(n:ℝ) := by
      have a : g = fun x => 1 - if i = x then (1:ℝ) else 0 := by
        funext x; unfold g; split <;> norm_num
      rw [a, avg_sub, avg_eq]
      simp [avg]
    have h' : ∀ s, avg (fun x => g x * s) = avg g * s := by
      intro s; simp only [avg,← sum_mul]; ring
    rw [h', Nat.cast_succ, show -((l:ℝ)+1)/n = -1/n + -(l:ℝ)/n by ring, exp_add]
    apply mul_le_mul _ ih (div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity))
      (exp_pos _).le
    rw [hg]
    exact le_trans (le_of_eq (show 1-1/(n:ℝ) = -1/n+1 by ring)) (Real.add_one_le_exp _)

def covers (v : Sites n l) := ∀ i, i ∈ seen v

theorem cover_error [NeZero n] (hl : 2*n*log n ≤ (l:ℝ)) :
    avg (fun v : Sites n l => flag (¬ covers v)) ≤ 1/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h := union_bound univ (fun i (v : Sites n l) => i ∉ seen v)
  simp only [mem_univ,true_and] at h
  simp only [covers,not_forall]
  apply h.trans
  apply le_trans (sum_le_sum (s := univ) (fun i _ => missed (l := l) i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ) * exp (-(2*log n)) := by
      gcongr
      rw [div_le_iff₀ hn]
      linarith
    _ = _ := by rw [exp_neg, two_mul,exp_add,exp_log hn]; field_simp

theorem cover_square [NeZero n] (hl : 3*n*log n ≤ (l:ℝ)) :
    avg (fun v : Sites n l => flag (¬ covers v)) ≤ 1/(n:ℝ)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h := union_bound univ (fun i (v : Sites n l) => i ∉ seen v)
  simp only [mem_univ,true_and] at h
  simp only [covers,not_forall]
  apply h.trans
  apply le_trans (sum_le_sum (s := univ) (fun i _ => missed (l := l) i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ (n:ℝ) * exp (-(3*log n)) := by
      gcongr
      rw [div_le_iff₀ hn]
      linarith
    _ = _ := by
      rw [exp_neg,show 3*log n = log n+log n+log n by ring,exp_add,exp_add,exp_log hn]
      field_simp

/-- Every prefix of the first-visit order occurs along the site sequence. -/
def Available (v : Sites n l) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : ℕ, ∃ t ≤ l, ∀ i, ((e.symm i).val < k ↔ ∃ j : Fin l, j.val < t ∧ v j = i)

theorem ordering (v : Sites n l) (h : covers v) : ∃ e, Available v e := by
  have aux (i : Fin n) : ∃ t : Fin l, v t = i ∧ ∀ j, v j = i → t ≤ j := by
    let S := univ.filter fun j => v j = i
    have nh : S.Nonempty := by
      obtain ⟨j,_,hj⟩ := mem_image.mp (h i)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact ⟨S.min' nh,(mem_filter.mp (min'_mem S nh)).2,
      fun j hj => min'_le S _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  choose t ht hm using aux
  let e := Tuple.sort t
  have he : StrictMono (t ∘ e) := (Tuple.monotone_sort t).strictMono_of_injective
    ((Function.LeftInverse.injective (g := v) ht).comp e.injective)
  refine ⟨e, fun k => ?_⟩
  by_cases hk : k < n
  · let a := (⟨k,hk⟩ : Fin n)
    refine ⟨(t (e a)).val, (t (e a)).isLt.le, ?_⟩
    intro i
    change e.symm i < a ↔ _
    rw [← he.lt_iff_lt]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact ⟨fun hh => ⟨_,hh,ht i⟩,fun ⟨j,hj,eq⟩ => lt_of_le_of_lt (hm i j eq) hj⟩
  refine ⟨l, le_rfl, fun i => ⟨fun _ => ⟨t i,(t i).isLt,ht i⟩, fun _ => ?_⟩⟩
  omega

end OneMax.Local
