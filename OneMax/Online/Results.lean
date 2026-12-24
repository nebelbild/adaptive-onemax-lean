import OneMax.Online.Value
noncomputable section
namespace OneMax.Local.Online
open Finset Real Filter
open scoped Topology Classical

variable {n q : ℕ} {B : Caps} {r : Rule} {b : ℕ → Caps} {δ c : ℝ}

/-- Finite upper bound on the success probability of legal programs. -/
theorem ceiling (hn : 4 ≤ n) (hq : 0 < q) :
    V n r B q ≤ upper n q 1 (B.M n) (B.H n) := by
  rw [value_eq hn]
  exact (game r B hn).ceiling (by omega) hq

/-- Fill the dimensions below four to obtain a family indexed by ℕ. -/
private def family (r : Rule) (b : ℕ → Caps) : Games r b :=
  fun n => if hn : 4 ≤ n then game r (b n) hn else complete r (b n) (fun _ => ∅)

/-- Theorem 1 for fixed tolerance. -/
theorem local_complexity (S : Setup r b δ) :
    (∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ᶠ n in atTop,
      d ≤ (star n r (b n) δ:ℝ)*(log (2+(b n).a n)/log 2)/n ∧
      (star n r (b n) δ:ℝ)*(log (2+(b n).a n)/log 2)/n ≤ D) ∧
    (Tendsto (fun n => (b n).a n) atTop atTop →
      Tendsto (fun n => (star n r (b n) δ:ℝ)*(b n).h n/n) atTop (𝓝 2)) := by
  obtain ⟨⟨d,D,hd,hD,l⟩,p⟩ := game_query_complexity (family r b) S
  refine ⟨⟨d,D,hd,hD,?_⟩,fun ha => (p ha).congr' ?_⟩
  · filter_upwards [l,eventually_ge_atTop 4] with n h hn
    simpa only [orderCost,family,dif_pos hn,cost_eq hn] using h
  filter_upwards [eventually_ge_atTop 4] with n hn
  simp only [Local.cost,family,dif_pos hn,cost_eq hn]

/-- Theorem 1 for uniform sites at tolerance `1/n`. -/
theorem vanishing_tolerance (L : Regime b)
    (sites : ∀ᶠ n in atTop, uniformSize (b n) n)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) :
    Tendsto (fun n => (star n .uniform (b n) (1 / n) : ℝ)*(b n).h n/n) atTop (𝓝 2) := by
  have S : Setup .uniform b (1/2) := ⟨L,by norm_num,by norm_num,fun _ => ⟨by norm_num,sites⟩⟩
  have hp := (grows_h ha).eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro a h
    filter_upwards [((local_complexity S).2 ha).eventually_const_lt h,
      (growing.const_div_atTop 1).eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
      hp,eventually_ge_atTop 4] with n lo e ht hn
    have ok := (least (r := .uniform) (B := b n) hn
      (show 0 ≤ (1:ℝ)/n by positivity)).1
    have mono : star n .uniform (b n) (1/2) ≤ star n .uniform (b n) (1/n) :=
      (least hn S.nonneg).2 ⟨ok.1,(sub_le_sub_left e.le _).trans ok.2⟩
    apply lo.trans_le
    gcongr
  intro a h
  obtain ⟨c,hc,hca⟩ := exists_between h
  obtain ⟨h₀,H⟩ := uniform_precise (ρ := 1) zero_lt_one (show 2*1 < c by linarith)
  have lim : Tendsto (fun n => ((b n).budget c n:ℝ)*(b n).h n/n) atTop (𝓝 c) := by
    apply (local_rate L ha (by linarith : 0 < c)).congr'
    exact Eventually.of_forall fun n => by dsimp only; ring
  filter_upwards [H,(grows_h ha).eventually (eventually_ge_atTop h₀),
    hp,L.legal,sites,lim.eventually_lt_const hca,eventually_ge_atTop 4]
      with n obtainPlan large ht legal size close hn
  obtain ⟨U,q,u,v,w,p⟩ := obtainPlan (b n) legal size large n le_rfl (by simp)
  rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)] at p
  have le : star n .uniform (b n) (1/n) ≤ (b n).budget c n := by
    rw [cost_eq hn]
    let G := game .uniform (b n) hn
    have opt := G.least (show 0 ≤ (1:ℝ)/n by positivity)
    rcases le_total (b n).B ((b n).budget c n) with hB|hB
    · exact opt.1.1.trans hB
    exact opt.2 ⟨hB,(sub_le_sub_right (G.bounded _) _).trans
      (p.trans (G.achieves (G.batches rfl _ U ⟨q,u,v,w⟩)))⟩
  apply lt_of_le_of_lt _ close
  gcongr

/-- Theorem 2 for either success criterion. -/
theorem local_exponent (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 0 < c) (hc' : c < 2) :
    let p := fun n => V n r (b n) ⌊c*n/(b n).h n⌋₊
    (∀ᶠ n in atTop, 0 < p n) ∧
      Tendsto (fun n => log (p n) / log 2 / n) atTop (𝓝 (-1+c/2)) := by
  obtain ⟨pos,lim⟩ := game_success_exponent (family r b) S ha hc hc'
  refine ⟨?_,lim.congr' ?_⟩
  · filter_upwards [pos,eventually_ge_atTop 4] with n h hn
    simpa only [Caps.budget,family,dif_pos hn,value_eq hn] using h
  filter_upwards [eventually_ge_atTop 4] with n hn
  simp only [rateAt,Caps.budget,family,dif_pos hn,value_eq hn]

open OneMax.Local.Zero

theorem match_iff (hn : 4 ≤ n) (hb : B.allows n) :
    V n .uniform B q = bench n B.B ↔ cutoff B.hit n ≤ q := by
  rw [value_eq hn]
  let G := game .uniform B hn
  constructor
  · intro eq
    by_contra! small
    have e : G.V q ≤ (((possible n B.B).card - 1:ℕ):ℝ)/(pairs n B.B).card := by
      apply csSup_le ⟨0,G.zero q⟩
      rintro p ⟨W,t,h⟩
      exact h.trans ((bounded t hn hb.1).2 small)
    rw [show G.V q = _ from eq] at e
    have hp := has_pair hn B.B
    have ht : 0 < (pairs n B.B).card := hp.trans_le (card_le_card (filter_subset ..))
    apply e.not_gt
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast Nat.sub_lt hp (by decide)
  intro le
  apply le_antisymm _ (G.achieves (G.more le (benchmark hn hb.2)))
  apply csSup_le ⟨0,G.zero q⟩
  rintro p ⟨W,t,h⟩
  exact h.trans (bounded t hn hb.1).1

/-- Proposition 7 gives the least query budget for exact matching at uniform sites. -/
theorem exact_queries (hn : 4 ≤ n) (hb : B.allows n) :
    IsLeast {q | q ≤ B.B ∧ V n .uniform B B.B ≤ V n .uniform B q}
      (if B.hit then n-1 else n) := by
  have l : cutoff B.hit n ≤ B.B := by
    have := hb.1
    unfold cutoff; split <;> omega
  rw [(match_iff hn hb).mpr l]
  refine ⟨⟨l,((match_iff hn hb).mpr le_rfl).ge⟩,?_⟩
  intro q hq
  apply (match_iff hn hb).mp
  apply le_antisymm _ hq.2
  rw [← (match_iff hn hb).mpr l,value_eq hn,value_eq hn]
  exact (game .uniform B hn).mono hq.1

end OneMax.Local.Online
