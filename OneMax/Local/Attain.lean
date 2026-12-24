import OneMax.Local.Game
noncomputable section
namespace OneMax.Local
open Real Filter Finset
open scoped Topology Classical

variable {r : Rule} {b : ℕ → Caps} {δ ρ c ε : ℝ}
abbrev Games (r : Rule) (b : ℕ → Caps) := ∀ n, Game n r (b n)

structure Setup (r : Rule) (b : ℕ → Caps) (δ : ℝ) : Prop extends Regime b where
  nonneg : 0 ≤ δ
  small_error : δ < 1
  coin : r = .uniform → 0 < δ ∧ ∀ᶠ n in atTop, uniformSize (b n) n

lemma base_close (G : Games r b) (S : Setup r b δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, 1-ε ≤ (G n).V n := by
  have h := (growing.const_div_atTop 1).eventually_lt_const he
  have hevent : ∀ᶠ n in atTop, r = .uniform → uniformSize (b n) n := by
    by_cases hr : r = .uniform
    · exact ((S.coin hr).2).mono fun _ hn _ => hn
    exact Eventually.of_forall fun _ a => (hr a).elim
  filter_upwards [h,S.legal,eventually_gt_atTop 0,hevent] with n h₁ hl hn hu
  letI : NeZero n := ⟨hn.ne'⟩
  apply le_trans _ ((G n).achieves ((G n).sweep hn hl))
  cases r with
  | chosen => exact sub_le_self _ he.le
  | uniform =>
    have ht : 32*n*log n ≤ ((b n).B:ℝ) := Nat.ceil_le.mp (hu rfl)
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hh : 2*n*log n ≤ ((b n).B:ℝ) := by nlinarith [log_nonneg hn']
    have hsub := cover_error hh
    have hx : (fun v : Sites n (b n).B => flag (¬ covers v)) =
        (fun v => 1 - flag (covers v)) := by
      funext v; unfold flag; split_ifs <;> simp_all
    rw [hx,avg_sub,avg_eq] at hsub
    rw [baseline]
    linarith

lemma nearly (G : Games r b) (L : Regime b)
    (unif : r = .uniform → ∀ᶠ n in atTop, uniformSize (b n) n)
    (hp : 0 < ρ) (hc : 2*ρ < c)
    (he : 0 ≤ ε) (hu : r = .uniform → 0 < ε) :
    ∃ h₀ : ℝ, ∀ᶠ n in atTop, h₀ ≤ (b n).h n →
      ∀ m ≤ n, (m:ℝ) ≤ ρ*n → (2:ℝ)^m*(1-ε)/2^n ≤ (G n).V ((b n).budget c n) := by
  cases r with
  | chosen =>
    obtain ⟨h₀,ht⟩ := chosen hp hc
    refine ⟨h₀,?_⟩
    filter_upwards [L.legal,eventually_gt_atTop 0] with n hl hn
    intro hh m hm hr
    obtain ⟨T,hq,hb,hp',hw,hs⟩ := ht n _ hn hl hh m hm hr
    apply le_trans _ ((G n).achieves ((G n).masks rfl _ T ⟨hq,hb,hp',hw⟩))
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (mul_le_of_le_one_right (by positivity) (sub_le_self _ he)).trans
    exact_mod_cast hs
  | uniform =>
    obtain ⟨h₀,ht⟩ := uniform hp hc (hu rfl)
    refine ⟨h₀,?_⟩
    filter_upwards [ht,L.legal,unif rfl] with n h hl hs
    intro hh m hm hr
    obtain ⟨U,hq,hb,hp',hw,ha⟩ := h _ hl hs hh m hm hr
    exact ha.trans ((G n).achieves ((G n).batches rfl _ U ⟨hq,hb,hp',hw⟩))

lemma enough (G : Games r b) (S : Setup r b δ) (hc : 2 < c) :
    ∃ h₀ : ℝ, ∀ᶠ n in atTop, h₀ ≤ (b n).h n →
      (G n).star δ ≤ (b n).budget c n := by
  obtain ⟨h₀,h⟩ := nearly G S.toRegime (fun h => (S.coin h).2) (ρ := 1)
    zero_lt_one (by linarith : 2*1 < c) S.nonneg (fun h => (S.coin h).1)
  refine ⟨h₀,?_⟩
  filter_upwards [h] with n hn
  intro hh
  rcases le_total (b n).B ((b n).budget c n) with ht|ht
  · exact ((G n).least S.nonneg).1.1.trans ht
  have hs := hn hh n le_rfl (by simp)
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)] at hs
  exact ((G n).least S.nonneg).2
    ⟨ht, (sub_le_sub_right ((G n).bounded _) _).trans hs⟩

lemma star_linear (G : Games r b) (S : Setup r b δ) :
    ∀ᶠ n in atTop, (G n).star δ ≤ n := by
  cases r with
  | chosen =>
    filter_upwards [S.legal,eventually_gt_atTop 0] with n hl hn
    exact ((G n).least S.nonneg).2 ⟨hl.1,
      (sub_le_self _ S.nonneg).trans (((G n).bounded _).trans
        ((G n).achieves ((G n).sweep hn hl)))⟩
  | uniform =>
    filter_upwards [S.legal, base_close G S (S.coin rfl).1] with n hl hh
    exact ((G n).least S.nonneg).2 ⟨hl.1,
      (sub_le_sub_right ((G n).bounded _) _).trans hh⟩

end OneMax.Local
