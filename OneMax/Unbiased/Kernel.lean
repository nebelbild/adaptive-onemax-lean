import OneMax.Unbiased.Operator

noncomputable section
namespace OneMax.Unbiased
open Paper Local Finset MeasureTheory Filter Real
open scoped Classical ENNReal Topology
variable {n q : ℕ}

variable {h : List ℤ} (f : List ℤ → Bits n)

def fiber (h : List ℤ) (P : Parents n h) :=
  univ.filter fun g : Frame n => ∀ i : Fin h.length, g.val (f (h.take i.val)) = P i

def mass (h : List ℤ) (P : Parents n h) (x : Bits n) :=
  ((fiber f h P).filter fun g => g.val (f h) = x).card

lemma moved (P : Parents n h) (g : Frame n) (e : Frame n) :
    shift g e ∈ fiber f h (g.val ∘ P) ↔ e ∈ fiber f h P := by
  simp [fiber,shift]

lemma invariant (P : Parents n h) (g : Frame n) (x : Bits n) :
    (fiber f h (g.val ∘ P)).card = (fiber f h P).card ∧
    mass f h (g.val ∘ P) (g.val x) = mass f h P x := by
  have ep : fiber f h (g.val ∘ P) = (fiber f h P).image (shift g) := by
    ext w
    obtain ⟨e,rfl⟩ := (shift g).surjective w
    rw [moved]
    simp [mem_image]
  constructor
  · rw [ep,card_image_of_injective _ (shift g).injective]
  unfold mass
  rw [ep,filter_image,card_image_of_injective _ (shift g).injective]
  simp [shift]

lemma partition {α β : Type} [Fintype β] [DecidableEq β] (s : Finset α) (p : α → β) :
    ∑ x : β, (s.filter fun w => p w = x).card = s.card :=
  (card_eq_sum_card_fiberwise (s := s) (t := (univ : Finset β)) (f := p)
    (fun _ _ => mem_univ _)).symm

def law (h : List ℤ) : Operator n h where
  K P x := if (fiber f h P).card = 0 then 1 / (2:ℝ)^n
    else (mass f h P x : ℝ)/(fiber f h P).card
  positive _ _ := by split <;> positivity
  total P := by
    by_cases e : (fiber f h P).card = 0
    · simp [e]
    have total : ∑ x, mass f h P x = (fiber f h P).card := by
      exact partition (fiber f h P) (fun w => w.val (f h))
    simp only [if_neg e,← sum_div,← Nat.cast_sum,total]
    exact div_self (by exact_mod_cast e)
  symmetry g P x := by
    rw [(invariant f P g x).1,(invariant f P g x).2]

lemma split_mass (P : Parents n h) (x : Bits n) :
    (mass f h P x:ℝ) = (fiber f h P).card * (law f h).K P x := by
  by_cases e : (fiber f h P).card = 0
  · have a := card_eq_zero.mp e
    simp [mass,a]
  simp only [law,if_neg e]
  rw [mul_div_cancel₀ _ (by exact_mod_cast e : ((fiber f h P).card:ℝ) ≠ 0)]

local instance : MeasurableSpace (Frame n) := ⊤
local instance : MeasurableSingletonClass (Frame n) := ⟨fun _ => trivial⟩

def uniform (n : ℕ) : Measure (Frame n) :=
  (Fintype.card (Frame n) : ℝ≥0∞)⁻¹ • Measure.count

local instance : IsProbabilityMeasure (uniform n) := by
  constructor
  rw [uniform,← coe_univ,Measure.smul_apply,Measure.count_apply_finset,card_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)

lemma weight (s : Finset (Frame n)) :
    (uniform n).real (s : Set (Frame n)) = (Fintype.card (Frame n):ℝ)⁻¹ * s.card := by
  rw [uniform,measureReal_def,Measure.smul_apply,Measure.count_apply_finset,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast]

def rotated : Algorithm n where
  Tape := Frame n
  μ := uniform n
  policy g s := some (g.val (f s))
  events _ _ := MeasurableSet.of_discrete

attribute [local instance] Algorithm.space Algorithm.prob

theorem admissible : legal (rotated f) := by
  intro h
  have allSets (S : Set (rotated f).Tape) : MeasurableSet S := by
    change MeasurableSet (α := Frame n) S
    exact MeasurableSet.of_discrete
  refine ⟨law f h,fun P => ⟨allSets _,fun x => ⟨allSets _,?_⟩⟩⟩
  let s := fiber f h P
  let t := s.filter fun e => e.val (f h) = x
  have e : {w | previous h P ((rotated f).policy w)} = (s : Set (Frame n)) := by
    ext; simp [previous,rotated,s,fiber]
  have j : {w | previous h P ((rotated f).policy w) ∧ (rotated f).policy w h = some x} =
      (t : Set (Frame n)) := by ext; simp [previous,rotated,t,s,fiber]
  rw [j,e]
  change (uniform n).real _ = (uniform n).real _ * _
  rw [weight,weight,mul_assoc]
  exact congrArg (_ * ·) (split_mass f P x)

end OneMax.Unbiased
