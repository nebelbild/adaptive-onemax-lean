import OneMax.Local.Scored
import OneMax.Local.Exponent

noncomputable section
namespace OneMax.Local
open Finset Real Filter Paper MeasureTheory
open scoped Classical Topology ENNReal
variable {n q : ℕ} {ρ c : ℝ}
attribute [local instance] Static.fin Randomized.space Randomized.prob

/-- Separate a full subcube, paying also for the final guess as a query. -/
theorem prefix_plan (hp : 0 < ρ) (hc : 2*ρ < c) (ht : ρ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ T : Static n, T.count + 1 ≤ horizon c n ∧
       2^⌊ρ*n⌋₊ ≤ T.successes.card := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  obtain ⟨h₀,h⟩ := chosen hp hd
  have hdiv : Tendsto binaryLog atTop atTop :=
    (tendsto_log_atTop.comp growing).atTop_div_const ln2
  have hgap : Tendsto (fun n : ℕ => binaryLog n / (n:ℝ)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp growing
    simpa only [binaryLog,zero_div,div_right_comm] using hz.div_const (log 2)
  filter_upwards [hdiv.eventually (eventually_ge_atTop h₀),eventually_gt_atTop 1,
    hgap.eventually_lt_const (sub_pos.mpr hd')] with n hh hn he'
  let B : Caps := ⟨n*n,n*n,n*n,false⟩
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn₀ : 0 < n := by omega
  have hl : B.allows n := ⟨Nat.le_mul_of_pos_left n hn₀,Nat.le_mul_of_pos_left n hn₀⟩
  have hn'' : (0:ℝ) < n := by linarith
  have he : B.h n = binaryLog n := by
    simp [B,Caps.h,Caps.a,binaryLog,mul_div_cancel_right₀ _ hn''.ne']
  have hm : (⌊ρ*n⌋₊:ℝ) ≤ ρ*n := Nat.floor_le (by positivity)
  have hm' : ⌊ρ*n⌋₊ ≤ n := by exact_mod_cast hm.trans (mul_le_of_le_one_left hn''.le ht)
  obtain ⟨T,ht,_,_,_,hs⟩ := h n B hn₀ hl (hh.trans he.ge) _ hm' hm
  refine ⟨T, Nat.le_floor ?_,hs⟩
  have hp' : 0 < binaryLog n := div_pos (log_pos hn') ln2
  have hd0 : 0 < d := by linarith
  unfold Caps.budget at ht
  rw [he] at ht
  have hb : (T.count:ℝ) ≤ d*n/binaryLog n :=
    (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  rw [div_lt_iff₀ hn''] at he'
  rw [le_div_iff₀ hp'] at hb ⊢
  push_cast
  linarith

def withGuess (X : Fin q → Bits n) (g : List ℤ → Bits n) : Policy n :=
  fun h => some (if hq : h.length < q then X ⟨h.length,hq⟩ else g h)

lemma reaches (X : Fin q → Bits n) (g : List ℤ → Bits n) (z : Bits n)
    (ok : g (responses X z) = z) : Hit (withGuess X g) z (q+1) := by
  have pay (i : ℕ) (hi : i ≤ q) :
      play (withGuess X g) z i = some (List.ofFn fun j : Fin i => score (X (j.castLE hi)) z) := by
    induction i with
    | zero => simp [play]
    | succ i ih =>
      have hl : i < q := hi
      rw [play,ih hl.le,List.ofFn_succ']
      simp [withGuess,hl,score_eq,List.concat_eq_append,Fin.last]
  refine ⟨q,Nat.lt_succ_self _,(query_eq ..).symm.trans ?_⟩
  have hq : play (withGuess X g) z q = some (responses X z) := pay q le_rfl
  rw [query,hq,Option.bind_some,withGuess,dif_neg (by simp [responses]),ok]

def Static.rows (T : Static n) : Fin T.count → Bits n :=
  Fin.cons (zeroBits n) (T.query ∘ (Fintype.equivFin T.I).symm)

lemma output_unique (T : Static n) {x y : Bits n}
    (he : ∀ i, score (T.rows i) x = score (T.rows i) y) : T.output x = T.output y := by
  have h₀ : score (zeroBits n) x = score (zeroBits n) y := by
    simpa [Static.rows] using he (0 : Fin (Fintype.card T.I + 1))
  have h₁ : (fun i => score (T.query i) x) = (fun i => score (T.query i) y) := by
    funext i
    simpa [Static.rows] using he ((Fintype.equivFin T.I) i).succ
  rw [Static.output,Static.output,h₀,h₁]

lemma can_hit (T : Static n) (hq : T.count + 1 ≤ q) :
    ∃ A : Randomized n, (T.successes.card:ℝ)/2^n ≤ A.uniformHit q := by
  let g := T.output ∘ Function.invFun (responses T.rows)
  let P := withGuess T.rows g
  let A := asTree (deterministic P)
  have good (z) (hz : z ∈ T.successes) : Hit P z q := by
    apply hit_mono _ hq
    apply reaches
    have he := Function.invFun_eq (f := responses T.rows) (show ∃ y, responses T.rows y =
      responses T.rows z from ⟨z,rfl⟩)
    exact (output_unique T (congrFun (List.ofFn_injective he))).trans ((mem_filter.mp hz).2)
  refine ⟨A,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  rw [show (T.successes.card : ℝ) = ∑ _ ∈ T.successes, (1:ℝ) by simp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T.successes)
    (fun _ _ _ => measureReal_nonneg))
  apply sum_le_sum
  intro z hz
  have he : A.event z q = Set.univ :=
    Set.eq_univ_of_forall fun _ => (firstHit_le P z q).mpr (good z hz)
  rw [he,measureReal_univ_eq_one]

end OneMax.Local
