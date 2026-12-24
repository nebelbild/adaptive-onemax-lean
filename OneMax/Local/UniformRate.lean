import OneMax.Local.Charges
noncomputable section
namespace OneMax.Local
open Real Finset Filter
open scoped Classical Topology

/-- Query and movement budgets for a prescribed subcube with uniform sites. -/
theorem uniform_precise {ρ c : ℝ} (hp : 0 < ρ) (hc : 2*ρ < c) :
    ∃ h₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : Caps, B.allows n → uniformSize B n → h₀ ≤ B.h n →
    ∀ m ≤ n, (m:ℝ) ≤ ρ*n → ∃ U : Plan n, U.queries ≤ B.budget c n ∧
      U.calls ≤ B.B ∧ U.changes ≤ B.P ∧ U.changes ≤ B.w ∧
      (2:ℝ)^m*(1-1/n)/2^n ≤ U.probability := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have hd₀ : 0 < d := by linarith
  have hc₀ : 0 < c := by linarith
  have h2 := ln2
  obtain ⟨r,hr,hr'⟩ := exists_between
    (show ρ*log 2/d < log 2/2 by rw [div_lt_iff₀ hd₀]; nlinarith)
  have hr₀ : 0 < r := lt_trans (by positivity) hr
  have hδ : ρ*log 2 - r*d < 0 := sub_neg.mpr ((div_lt_iff₀ hd₀).mp hr)
  have hδ' : 0 < log 2 - 2*r := by linarith
  have hevent : ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ 12 ≤ (c-d)*h ∧ 4*c ≤ h ∧
      16*h^4 ≤ exp (log 2*h) ∧ 16*h^4 ≤ exp ((log 2-2*r)*h) := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4*c),
      (tendsto_id.const_mul_atTop (sub_pos.mpr hd')).eventually (eventually_ge_atTop 12),
      beats_poly h2, beats_poly hδ'] with h h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₃,h₂,h₄,h₅⟩
  obtain ⟨h₀,hmain⟩ := eventually_atTop.mp hevent
  refine ⟨h₀,?_⟩
  let k := -(ρ*log 2-r*d)
  have hk : 0 < k := neg_pos.mpr hδ
  have hh' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (growing.const_mul_atTop hk)
  filter_upwards [hh'.eventually_lt_const (show 0 < k/2 by positivity),eventually_ge_atTop 6]
      with n hn' hn6
  have hn : 0 < n := by omega
  have hn₆ : (6:ℝ) ≤ n := by exact_mod_cast hn6
  have err : exp ((ρ*log 2-r*d)*n) + 3/(n:ℝ)^2 ≤ 1/n := by
    change (k*n)^1 * exp (-(k*n)) < k/2 at hn'
    rw [pow_one, show -(k*n) = (ρ*log 2-r*d)*n by unfold k; ring] at hn'
    have e : (n:ℝ) * exp ((ρ*log 2-r*d)*n) ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ hk
      linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)]
  intro B hb hs hbig m hm hρ
  letI : NeZero n := ⟨hn.ne'⟩
  let h := B.h n
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hmain h hbig
  have hpos : 0 < h := zero_lt_one.trans_le h₁
  change 16*(B.h n)^4 ≤ exp (log 2*B.h n) at h₄
  rw [exp_h B hn hb] at h₄
  have hh : 1 ≤ (B.h n)^4 := one_le_pow₀ h₁
  have ha : 8 ≤ B.a n := by linarith
  have hn₀ : (B.h n)^4 ≤ (n:ℝ) := by linarith [B.size n]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin n) (by simpa using hm)
  let U : Plan n := {
    l := ⌊B.a n⌋₊, j := tests n h d, T := spanTime n
    K := width h, N := groups n h, s := errors n h
    C := univ.image (pad e)
    hk := Nat.ceil_pos.mpr (by positivity), blocks := covers_all n h hpos }
  have hq : U.queries ≤ B.budget c n := test_count hd₀ h₁ h₂ hn₀
  have hj : U.j ≤ B.budget c n := le_trans (by unfold Plan.queries; omega) hq
  obtain ⟨b₁,b₂,b₃⟩ := charges hc₀ B hn hb hs ha h₃ hpos hj
  refine ⟨U,hq,b₁,b₂,b₃,?_⟩
  have hC : (U.C.card:ℝ) = 2^m := by
    change ((univ.image (pad e)).card:ℝ) = _
    rw [card_image_of_injective _ (pad_inj _),card_univ,bits_card]; push_cast; rfl
  rw [← hC]
  apply U.mass
  intro z hz
  have hl : U.l ≤ n := Nat.floor_le_of_le (B.size n)
  apply le_trans _ (U.finite hl (Nat.le_ceil _) (exp_pos _).le (gap_size B hn hb hpos h₅) hz)
  rw [hC]
  exact sub_le_sub_left ((add_le_add_right (risk hd₀ hr₀ hpos hρ) _).trans err) _

theorem uniform {ρ c ε : ℝ} (hp : 0 < ρ) (hc : 2*ρ < c) (he : 0 < ε) :
    ∃ h₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : Caps, B.allows n → uniformSize B n → h₀ ≤ B.h n →
    ∀ m ≤ n, (m:ℝ) ≤ ρ*n → ∃ U : Plan n, U.queries ≤ B.budget c n ∧
      U.calls ≤ B.B ∧ U.changes ≤ B.P ∧ U.changes ≤ B.w ∧
      (2:ℝ)^m*(1-ε)/2^n ≤ U.probability := by
  obtain ⟨h₀,ht⟩ := uniform_precise hp hc
  refine ⟨h₀,?_⟩
  filter_upwards [ht,(growing.const_div_atTop 1).eventually_lt_const he] with n h le
  intro B hb hs hh m hm hρ
  obtain ⟨U,q,u,v,w,p⟩ := h B hb hs hh m hm hρ
  refine ⟨U,q,u,v,w,le_trans ?_ p⟩
  gcongr

end OneMax.Local
