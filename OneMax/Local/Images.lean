import OneMax.Local.Birth

/-! Count distinct transcripts by choosing a representative from each fiber of the
answer map. -/
noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical RealInnerProductSpace

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n q r M : ℕ}

lemma representatives {β : Type*} [DecidableEq β] (a : α → β) :
    ∃ f : ↥(univ.image a) → α, ∀ b, a (f b) = b.val := by
  have h (b : ↥(univ.image a)) : ∃ x, a x = b.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp b.property
    exact ⟨x,hx⟩
  exact ⟨fun b => (h b).choose,fun b => (h b).choose_spec⟩

/-- The transcript bound uses the radius R of the target set. -/
theorem variable_scales (hq : 0 < q) {R Δ : ℝ} (hΔ : 0 < Δ)
    (u : E) (z : α → E) (X : α → Fin q → E) (a : α → Fin q → ℤ)
    (D : α → Fin q → ℝ) (hz : ∀ x, ‖z x - u‖ ≤ R)
    (pred : ∀ x y i, Prior a x y i → X x i = X y i ∧ D x i = D y i ∧
      (a x i:ℝ) - ⟪X x i,z x⟫ = (a y i:ℝ) - ⟪X y i,z y⟫)
    (hd : ∀ x i, max 1 (‖res (X x) i‖^2) ≤ D x i)
    (hv : ∀ x, (∏ i, D x i) ≤ Δ^q) :
    ((univ.image a).card:ℝ) ≤ (2*π*exp 1*Δ*(R^2/q+1/12))^((q:ℝ)/2) := by
  obtain ⟨f,hf⟩ := representatives a
  rw [← Fintype.card_coe]
  apply scales hq (sq_nonneg R) hΔ (fun b => z (f b) - u) (X ∘ f)
    (a ∘ f) (D ∘ f) (fun b => pow_le_pow_left₀ (norm_nonneg _) (hz _) _)
    _ (fun b => hd (f b)) (fun b => hv (f b))
  · intro x y he
    exact Subtype.ext ((hf x).symm.trans (he.trans (hf y)))
  intro x y i h
  obtain ⟨h₁,h₂,h₃⟩ := pred (f x) (f y) i h
  refine ⟨h₁,h₂,?_⟩
  simp only [Function.comp_apply, inner_sub_right,h₁]
  rw [h₁] at h₃
  linarith

/-- Count distinct overlap sequences at a fixed initial score under the common-prefix
condition. -/
theorem order_of_birth (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (z : α → Bits n) (X : α → Fin q → Bits n)
    (archive : ∀ x, Archive (X x) r M)
    (initial : ∀ x y, score (zeroBits n) (z x) = score (zeroBits n) (z y))
    (predict : ∀ x y i, Prior (fun t j => score (X t j) (z t)) x y i → X x i = X y i) :
    ((univ.image fun x i => overlap (X x i) (z x)).card:ℝ) ≤
      (2*π*exp 1 * min (n:ℝ) (2*r+(M:ℝ)/q) * (n/(4*(q:ℝ))+1/12))^((q:ℝ)/2) := by
  let a x i := overlap (X x i) (z x)
  obtain ⟨f,hf⟩ := representatives a
  rw [← Fintype.card_coe]
  apply birth hn hq hr (z ∘ f) (X ∘ f) (fun b => archive (f b))
    (fun x y => initial (f x) (f y)) (fun x y => predict (f x) (f y))
  intro x y he
  apply Subtype.ext
  rw [← hf x,← hf y]
  funext i
  have hxy := predict (f x) (f y) i (fun j _ => he j)
  have hs := he i
  dsimp only [Function.comp_apply] at hs
  rw [scored (X (f x) i) (z (f x)),scored (X (f y) i) (z (f y)),
    hxy,initial (f x) (f y)] at hs
  unfold a
  rw [hxy]
  omega

end OneMax.Local
