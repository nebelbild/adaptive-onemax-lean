import OneMax.Local.BlockRate
import OneMax.Operational

/-! Query the separating masks, then query the decoded target. -/

noncomputable section
namespace OneMax.Local
open Paper Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology
variable {n q : ℕ}

def responses (X : Fin q → Bits n) (z : Bits n) := List.ofFn fun i => score (X i) z

def execute (X : Fin q → Bits n) : Policy n :=
  fun h => some (if hq : h.length < q then X ⟨h.length,hq⟩
    else Function.invFun (responses X) h)

lemma observe (X : Fin q → Bits n) (z : Bits n) (i : ℕ) (hi : i ≤ q) :
    play (execute X) z i = some (List.ofFn fun j : Fin i => score (X (j.castLE hi)) z) := by
  induction i with
  | zero => simp [play]
  | succ i ih =>
    have hl : i < q := hi
    rw [play,ih hl.le,List.ofFn_succ']
    simp [execute,hl,score_eq,List.concat_eq_append,Fin.last]

theorem scored_limit (X : Fin q → Bits n) (h : Function.Injective (responses X)) :
    complexity n ≤ ((q+1:ℕ):ℝ≥0∞) := by
  have ok (z : Bits n) : time (execute X) z ≤ ((q+1:ℕ):ℝ≥0∞) := by
    rw [time_eq,firstHit_le]
    refine ⟨q,Nat.lt_succ_self _,(query_eq ..).symm.trans ?_⟩
    have hq : play (execute X) z q = some (responses X z) := observe X z q le_rfl
    rw [query,hq,Option.bind_some,execute,dif_neg (by simp [responses])]
    exact congrArg some (Function.leftInverse_invFun h z)
  rw [← minimax_eq]
  apply iInf_le_of_le (deterministic (execute X))
  apply iSup_le
  intro z
  simpa [deterministic] using (ok z)

attribute [local instance] Static.fin

lemma static_limit (T : Static n) (h : 2^n ≤ T.successes.card) :
    complexity n ≤ ((T.count+1:ℕ):ℝ≥0∞) := by
  have hu := eq_univ_of_card T.successes ((card_le_univ _).antisymm ((bits_card n).le.trans h))
  have ho (z : Bits n) : T.output z = z :=
    (mem_filter.mp (show z ∈ T.successes by simp [hu])).2
  let e := (Fintype.equivFin T.I).symm
  let X : Fin T.count → Bits n := Fin.cons (zeroBits n) (T.query ∘ e)
  apply scored_limit X
  intro x y he
  have hs := List.ofFn_injective he
  have h₀ : score (zeroBits n) x = score (zeroBits n) y := by
    simpa [X] using congrFun hs (0 : Fin (Fintype.card T.I + 1))
  have h₁ : (fun i => score (T.query i) x) = (fun i => score (T.query i) y) := by
    funext i
    simpa [X] using congrFun hs (e.symm i).succ
  exact (ho x).symm.trans ((show T.output x = T.output y by
    rw [Static.output,Static.output,h₀,h₁]).trans (ho y))


lemma free_ceiling {c : ℝ} (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, complexity n ≤ ((horizon c n+1:ℕ):ℝ≥0∞) := by
  obtain ⟨h₀,h⟩ := chosen zero_lt_one (show 2*(1:ℝ)<c by linarith)
  have hdiv : Tendsto binaryLog atTop atTop :=
    (tendsto_log_atTop.comp growing).atTop_div_const ln2
  filter_upwards [hdiv.eventually (eventually_ge_atTop h₀),eventually_gt_atTop 0] with n hh hn
  let B : Caps := ⟨n*n,n*n,n*n,false⟩
  have hl : B.allows n := ⟨Nat.le_mul_of_pos_left n hn,Nat.le_mul_of_pos_left n hn⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : B.h n = binaryLog n := by
    have hm : (n:ℝ)*n/n = n := mul_div_cancel_right₀ _ hn'.ne'
    simp [B,Caps.h,Caps.a,binaryLog,hm]
  obtain ⟨T,ht,_,_,_,hs⟩ := h n B hn hl (hh.trans he.ge) n le_rfl (by simp)
  apply (static_limit T hs).trans
  unfold Caps.budget at ht
  rw [he] at ht
  exact_mod_cast Nat.succ_le_succ ht

theorem full_limit :
    Tendsto (fun n : ℕ => complexity n * ENNReal.ofReal (binaryLog n / n)) atTop (𝓝 2) := by
  apply tendsto_of_le_liminf_of_limsup_le leading_two
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  have hfin := ne_top_of_lt hx'
  have hx2 : (2:ℝ) < x.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num : (0:ℝ) ≤ 2) hfin).mp (by norm_num; exact hx)
  obtain ⟨c,hc,hc'⟩ := exists_between hx2
  have hz : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp growing
  have hv := ((horizon_rate c (by linarith)).add hz).div_const (log 2)
  rw [add_zero,mul_div_cancel_right₀ _ ln2.ne'] at hv
  apply hx'.not_ge
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hv.eventually_lt_const hc',free_ceiling hc,eventually_gt_atTop 1] with n hv' hh hn
  apply (mul_le_mul' hh le_rfl).trans
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_iff_le_toReal hfin]
  push_cast
  unfold binaryLog
  exact le_of_eq_of_le (by ring) hv'.le

end OneMax.Local
