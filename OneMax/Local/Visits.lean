import OneMax.Local.Average

noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical

variable {n l : ℕ}

abbrev Sites (n t : ℕ) := Fin t → Fin n
def seen (v : Sites n l) := univ.image v
lemma seen_cons (i : Fin n) (v : Sites n l) :
    seen (Fin.cons (α := fun _ => Fin n) i v) = insert i (seen v) := by
  ext j
  simp [seen, Fin.exists_fin_succ, eq_comm]

def invHits (S V : Finset (Fin n)) : ℝ := 1 / (((S ∩ V).card:ℝ)+1)

private lemma drift {d s N : ℝ} (hd : 0 ≤ d) (hs : d ≤ s) (hn : 0 < N) :
    1/(d+1)+(s-d)*(1/(d+2)-1/(d+1))/N ≤
    (1+1/N)*(1/(d+1)) - s/(2*N)*(1/(d+1))^2 := by
  have a : 0 < d+1 := by linarith
  have b : 0 < d+2 := by linarith
  field_simp
  nlinarith [mul_nonneg hd (show 0 ≤ s by linarith)]

lemma new_site [NeZero n] (S V : Finset (Fin n)) :
    avg (fun i => invHits S (insert i V)) ≤
      (1+1/(n:ℝ))*invHits S V - S.card/(2*(n:ℝ))*(invHits S V)^2 := by
  let D := S ∩ V
  let R := S \ V
  let g := invHits S V
  let a := 1/((D.card:ℝ)+2)-g
  have step (i : Fin n) : invHits S (insert i V) = g + (if i ∈ R then a else 0) := by
    by_cases h : i ∈ R
    · obtain ⟨hi,hv⟩ := mem_sdiff.mp h
      have he : S ∩ insert i V = insert i D := by ext; simp [D]; grind
      have hn : i ∉ D := by simp [D,hv]
      rw [if_pos h, invHits, he, card_insert_of_notMem hn, Nat.cast_add,Nat.cast_one]
      unfold a; ring
    have he : S ∩ insert i V = D := by unfold R at h; ext; simp [D]; grind
    rw [if_neg h,add_zero,invHits,he]; rfl
  simp_rw [step]
  rw [avg_add,avg_eq,avg, ← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Fintype.card_fin]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd : (D.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card (inter_subset_left : D ⊆ S)
  have hr : (R.card:ℝ) = S.card - (D.card:ℝ) := by
    have he : R.card + D.card = S.card := card_sdiff_add_card_inter S V
    exact eq_sub_of_add_eq (by exact_mod_cast he)
  rw [hr]
  exact drift (Nat.cast_nonneg _) hd hn


private lemma recurrence {u N t : ℝ} (ht : 0 ≤ t) (hn : t+1 ≤ N) (hu : 0 ≤ u)
    (hb : u ≤ 4/(t+1)) :
    (1+1/N)*u-u^2 ≤ 4/(t+2) := by
  have nn : 0 < N := by linarith
  have hh : 1/N ≤ 2/(t+2) := by field_simp; linarith
  have he : (1+2/(t+2))*u-u^2 = t/(t+2)*u + (2/(t+2))^2 - (u-2/(t+2))^2 :=
    by field_simp; ring
  calc
    _ ≤ (1+2/(t+2))*u-u^2 := by gcongr
    _ ≤ t/(t+2)*(4/(t+1))+(2/(t+2))^2 := by
      rw [he]
      exact (sub_le_self _ (sq_nonneg _)).trans (by gcongr)
    _ ≤ _ := by field_simp; nlinarith

theorem inverse_avg [NeZero n] (S : Finset (Fin n)) (hl : l ≤ n) :
    (S.card/(2*(n:ℝ))) * avg (fun v : Sites n l => invHits S (seen v)) ≤ 4/((l:ℝ)+1) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := (S.card:ℝ)/(2*n)
  have ha : 0 ≤ a := by unfold a; positivity
  induction l with
  | zero =>
    have hh : (S.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin n)
    have hi : avg (fun v : Sites n 0 => invHits S (seen v)) ≤ 1 :=
      avg_bound fun _ => by unfold invHits; apply div_le_self <;> simp
    apply (mul_le_mul_of_nonneg_left hi ha).trans
    unfold a
    push_cast; field_simp; linarith
  | succ l ih =>
    let f := fun v : Sites n l => invHits S (seen v)
    have hf : 0 ≤ avg f := div_nonneg (sum_nonneg (fun _ _ => by unfold f invHits; positivity))
      (by positivity)
    have hle := recurrence (t := l) (N := n) (Nat.cast_nonneg _)
      (by exact_mod_cast hl) (mul_nonneg ha hf) (ih (by omega))
    rw [avg_cons,avg_swap, Nat.cast_succ, add_assoc, one_add_one_eq_two]
    apply le_trans _ hle
    have hh : avg (fun v : Sites n l => avg (fun i => invHits S (seen (Fin.cons i v)))) ≤
        avg (fun v => (1+1/(n:ℝ))*f v - a*(f v)^2) :=
      avg_le fun v => by simp_rw [seen_cons]; exact new_site S _
    apply (mul_le_mul_of_nonneg_left hh ha).trans
    rw [avg_sub,avg_scale,avg_scale]
    have h := mul_le_mul_of_nonneg_left (avg_sq f) (sq_nonneg a)
    linarith

end OneMax.Local
