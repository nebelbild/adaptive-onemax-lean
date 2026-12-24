import OneMax.Local.Script
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n l j q : ℕ} {B : Caps} {S : Finset (Bits n)}

lemma pref_dist (e : Equiv.Perm (Fin n)) (x : Bits n) (i : Fin n) :
    dist (pref e x (i.val+1)) (pref e x i.val) = 1 := by
  unfold dist
  rw [sum_eq_single_of_mem (e i) (mem_univ _)]
  · simp [pref]
  intro k _ hk
  have h : (e.symm k).val ≠ i.val := fun he => hk (e.symm_apply_eq.mp (Fin.ext he))
  simp only [pref,show ((e.symm k).val < i.val+1) ↔ ((e.symm k).val < i.val) by omega]
  simp

lemma store_all (e : Equiv.Perm (Fin n)) (x : Bits n) :
    ∃ W, Walk false x n W ∧ ∀ a, pref e x a ∈ W := by
  have aux (t : ℕ) (ht : t ≤ n) :
      ∃ W, Walk false (pref e x (n-t)) t W ∧ ∀ a, n-t ≤ a → pref e x a ∈ W := by
    induction t with
    | zero =>
      refine ⟨_, .done _,?_⟩
      intro a ha
      apply mem_singleton.mpr
      funext i
      simp [pref,show (e.symm i).val < a by omega]
    | succ t ih =>
      obtain ⟨W,w,h⟩ := ih (by omega)
      let i : Fin n := ⟨n-(t+1),by omega⟩
      have hh := pref_dist e x i
      rw [show i.val+1 = n-t by unfold i; dsimp; omega,symm_dist] at hh
      refine ⟨_,.step hh (.inl rfl) w,?_⟩
      intro a ha
      rcases eq_or_lt_of_le ha with rfl|h'
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_insert_of_mem (h a (by omega)))
  obtain ⟨W,w,h⟩ := aux n le_rfl
  rw [Nat.sub_self, show pref e x 0 = x by ext; simp [pref]] at w
  exact ⟨W,w,fun i => h i (by omega)⟩

lemma step_dist (x : Bits n) (w : Batch n l) : dist (step x w) x ≤ l := by
  rw [dist_card]
  have sub : diff (step x w) x ⊆ seen w.1 := by
    intro i hi; by_contra hn
    exact (mem_filter.mp hi).2 (if_neg hn)
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp))

def probes : {j : ℕ} → Bits n → Tape n l j → Fin j → Bits n
  | 0, _, _ => Fin.elim0
  | _+1, x, w => Fin.cons (step x (w 0)) (probes (step x (w 0)) (fun i => w i.succ))

lemma probes_pay (x z : Bits n) (w : Tape n l j) :
    (fun i => score (probes x w i) z) = readings z x w := by
  induction j generalizing x with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ j ih =>
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [probes, readings]
    simp only [probes,readings,Fin.cons_succ]
    exact congrFun (ih _ _) _

lemma store_probes (w : Tape n l j) (x y : Bits n) (e : Equiv.Perm (Fin n)) :
    ∃ k ≤ j*l+2*n, ∃ W, Walk false x k W ∧
      (∀ i, probes x w i ∈ W) ∧ ∀ i, pref e y i ∈ W := by
  induction j generalizing x with
  | zero =>
    obtain ⟨W,h,hm⟩ := store_all e y
    obtain ⟨V,hs,hv⟩ := h.prepend x
    refine ⟨_,?_,V,hv,fun i => Fin.elim0 i,fun i => hs (hm i)⟩
    have hd : dist x y ≤ n := by
      rw [dist_card]; exact (card_le_univ _).trans_eq (by simp)
    omega
  | succ j ih =>
    obtain ⟨k,hk,W,hw,h₁,h₂⟩ := ih (fun i => w i.succ) (step x (w 0))
    obtain ⟨V,hs,hv⟩ := hw.prepend x
    refine ⟨_,?_,V,hv,?_,fun i => hs (h₂ i)⟩
    · rw [Nat.succ_mul, symm_dist]
      have := step_dist x (w 0)
      omega
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [probes] using hs hw.mem
    simpa [probes] using hs (h₁ i)

attribute [local instance] Static.fin

theorem static_record (T : Static n) (ht : T.fits B q) :
    Nonempty (Replay T.successes q 1 (B.M n) (B.H n)) := by
  let e := (Fintype.equivFin T.I).symm
  let A : Script T.successes T.count := .fixed (Fin.append (T.query ∘ e)
    (fun _ : Fin 1 => zeroBits n))
  apply pad_replay _ ht.1
  apply A.records
  · intro x y h
    have h₀ : score (zeroBits n) x.val = score (zeroBits n) y.val := by
      simpa only [Script.data,A,Script.fixed,Fin.append_right] using
        congrFun h (Fin.natAdd (Fintype.card T.I) (0 : Fin 1))
    have h₁ : (fun i => score (T.query i) x.val) = (fun i => score (T.query i) y.val) := by
      funext i
      simpa [Script.data,A,Script.fixed] using congrFun h (Fin.castAdd 1 (e.symm i))
    have ex : T.output x.val = x.val := (mem_filter.mp x.property).2
    have ey : T.output y.val = y.val := (mem_filter.mp y.property).2
    exact Subtype.ext (ex.symm.trans ((show T.output x.val = T.output y.val by
      rw [Static.output,Static.output,h₀,h₁]).trans ey))
  intro z
  obtain ⟨k,hk,W,hw,_,h⟩ := T.walk z.val
  obtain ⟨_,hb,hp,hw'⟩ := ht
  refine ⟨k,le_min (by omega) (le_min (by omega) (by omega)),W,hw,?_⟩
  intro i
  refine Fin.addCases (m := Fintype.card T.I) (n := 1) ?_ ?_ i
  · intro j; simpa [A,Script.fixed] using h (e j)
  intro j; simpa [A,Script.fixed] using hw.mem

end OneMax.Local
