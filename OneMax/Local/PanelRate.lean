import OneMax.Local.PanelBudget
noncomputable section
namespace OneMax.Local.Panels
open Real Finset Filter
open scoped Classical Topology

/-- A fixed score panel for any prescribed subcube rate. Score disclosure
precedes the final walk. The benchmark tolerance is at most 1/n for m = n. -/
theorem supply {ρ c : ℝ} (hp : 0 < ρ) (hc : 2*ρ < c) :
    ∃ h₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : Caps, B.allows n → uniformSize B n → h₀ ≤ B.h n →
    ∀ m ≤ n, (m:ℝ) ≤ ρ*n → ∃ U : Plan n, fits U B (B.budget c n) ∧
      (2:ℝ)^m*(1-1/n)/2^n ≤ probability U := by
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have hd₀ : 0 < d := by linarith
  have hc₀ : 0 < c := by linarith
  have h2 := ln2
  obtain ⟨r,hr,hr'⟩ := exists_between
    (show ρ*log 2/d < log 2/2 by rw [div_lt_iff₀ hd₀]; nlinarith)
  have hr₀ : 0 < r := lt_trans (by positivity) hr
  have hδ : ρ*log 2 - r*d < 0 := sub_neg.mpr ((div_lt_iff₀ hd₀).mp hr)
  have hδ' : 0 < log 2 - 2*r := by linarith
  have hevent : ∀ᶠ h : ℝ in atTop, 2 ≤ h ∧ 64*scale ≤ h ∧ 20 ≤ (c-d)*h ∧ 8*c ≤ h ∧
      16*h^8 ≤ exp (log 2*h) ∧ 16*h^8 ≤ exp ((log 2-2*r)*h) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (8*c),
      eventually_ge_atTop (64*scale),
      (tendsto_id.const_mul_atTop (sub_pos.mpr hd')).eventually (eventually_ge_atTop 20),
      beats_eight h2, beats_eight hδ'] with h h₁ h₂ h₆ h₃ h₄ h₅
    exact ⟨h₁,h₆,h₃,h₂,h₄,h₅⟩
  obtain ⟨h₀,hmain⟩ := eventually_atTop.mp hevent
  refine ⟨h₀,?_⟩
  let k := -(ρ*log 2-r*d)
  have hk : 0 < k := neg_pos.mpr hδ
  have hh' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (growing.const_mul_atTop hk)
  filter_upwards [hh'.eventually_lt_const (show 0 < k/2 by positivity),eventually_ge_atTop 28]
      with n hn' hn6
  have hn : 0 < n := by omega
  have hn₆ : (28:ℝ) ≤ n := by exact_mod_cast hn6
  have err : exp ((ρ*log 2-r*d)*n) + 7/(n:ℝ)^2 + 1/(4*n) ≤ 1/n := by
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
  obtain ⟨h₇,h₆,h₂,h₃,h₄,h₅⟩ := hmain h hbig
  have h₁ : 1 ≤ h := by linarith
  have hpos : 0 < h := zero_lt_one.trans_le h₁
  change 16*(B.h n)^8 ≤ exp (log 2*B.h n) at h₄
  rw [exp_h B hn hb] at h₄
  have hh : 1 ≤ (B.h n)^8 := one_le_pow₀ h₁
  have ha : 16 ≤ B.a n := by linarith
  have hn₀ : (B.h n)^8 ≤ (n:ℝ) := by linarith [B.size n]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin n) (by simpa using hm)
  let U : Plan n := {
    l := ⌊B.a n⌋₊, j := tests n h d, T := spanTime n
    K := width h, N := groups n h, s := cut n h
    C := univ.image (pad e)
    hk := Nat.ceil_pos.mpr (by positivity), blocks := covers_all n h hpos }
  have hq : queries U ≤ B.budget c n := query_count hd₀ h₁ h₂
    ((pow_le_pow_right₀ h₁ (by decide : 4 ≤ 8)).trans hn₀)
  have hj : U.j ≤ B.budget c n := le_trans (by unfold queries; omega) hq
  obtain ⟨b₁,b₂,b₃⟩ := charge_seven hc₀ B hn hb hs ha h₃ hpos hj
  refine ⟨U,⟨hq,b₁,b₂,b₃⟩,?_⟩
  have hC : (U.C.card:ℝ) = 2^m := by
    change ((univ.image (pad e)).card:ℝ) = _
    rw [card_image_of_injective _ (pad_inj _),card_univ,bits_card]; push_cast; rfl
  rw [← hC]
  apply mass
  intro z hz
  have hl : U.l ≤ n := Nat.floor_le_of_le (B.size n)
  apply le_trans _ (finite U hl (Nat.le_ceil _) (valid h₇ h₆ hn₀) (exp_pos _).le
    (distant B hn hb hpos h₅) hz)
  rw [hC]
  apply sub_le_sub_left _ _
  exact (add_le_add_right (add_le_add_right (risk hd₀ hr₀ hpos hρ) _) _).trans err

end OneMax.Local.Panels
