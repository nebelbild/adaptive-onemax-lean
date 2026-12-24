import OneMax.Online.Game
import OneMax.Online.Program

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

open MeasureTheory
variable {B : Caps}

/-- Draw a program independently of the target and the sequence of sites. -/
structure Mixed (n : ℕ) (r : Rule) (B : Caps) (q : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  choose : Ω → Program n
  valid : ∀ ω, Legal r B q (choose ω)
  events : ∀ z v, MeasurableSet {ω | succeeds r B q (choose ω) z v}

attribute [local instance] Mixed.space Mixed.prob

lemma Mixed.meas (A : Mixed n r B q) :
    Measurable fun ω => rate (succeeds r B q (A.choose ω)) := by
  have e (z v) : Measurable fun ω => flag (succeeds r B q (A.choose ω) z v) := by
    let S := {ω | succeeds r B q (A.choose ω) z v}
    have eq : (fun ω => flag (succeeds r B q (A.choose ω) z v)) =
        S.indicator (fun _ => (1:ℝ)) := by
      funext ω
      by_cases h : succeeds r B q (A.choose ω) z v <;> simp [S,Set.indicator,flag,h]
    rw [eq]
    exact measurable_const.indicator (A.events z v)
  unfold rate avg
  exact (Finset.measurable_fun_sum _ fun z _ =>
    (Finset.measurable_fun_sum _ fun v _ => e z v).div_const _).div_const _

def Mixed.probability (A : Mixed n r B q) :=
  ∫ ω, rate (succeeds r B q (A.choose ω)) ∂A.μ

def V (n : ℕ) (r : Rule) (B : Caps) (q : ℕ) :=
  sSup (Set.range (Mixed.probability (n := n) (r := r) (B := B) (q := q)))

def star (n : ℕ) (r : Rule) (B : Caps) (δ : ℝ) :=
  sInf {q | q ≤ B.B ∧ V n r B B.B - δ ≤ V n r B q}

theorem value_eq (hn : 4 ≤ n) : V n r B q = (game r B hn).V q := by
  letI : NeZero n := ⟨by omega⟩
  let G := game r B hn
  let A := Set.range (Mixed.probability (n := n) (r := r) (B := B) (q := q))
  have lower (p : ℝ) (hp : p ∈ G.feasible q) : ∃ v ∈ A, p ≤ v := by
    obtain ⟨W,t,l⟩ := hp
    obtain ⟨c,lc,sc⟩ := correspondence.mp t
    let Z : Mixed n r B q := ⟨Unit,Measure.dirac (),fun _ => c,fun _ => lc,
      fun _ _ => MeasurableSet.of_discrete⟩
    refine ⟨_,⟨Z,rfl⟩,?_⟩
    have e : Z.probability = rate (succeeds r B q c) := by
      change (∫ _ : Unit, rate (succeeds r B q c) ∂(Measure.dirac ())) = _
      simp
    rw [e]
    apply l.trans
    apply avg_le; intro z; apply avg_le; intro v
    by_cases yes : W z v
    · rw [flag_eq (sc z v yes)]
      exact flag_le _
    rw [flag_no yes]
    exact flag_nn _
  have upper' (v : ℝ) (hv : v ∈ A) : v ≤ G.V q := by
    obtain ⟨Z,rfl⟩ := hv
    have e (ω) : rate (succeeds r B q (Z.choose ω)) ≤ G.V q :=
      G.achieves (q := q) ⟨_,correspondence.mpr ⟨_,Z.valid ω,fun _ _ => id⟩,le_rfl⟩
    have hi := (integrable_const (μ := Z.μ) (1:ℝ)).mono' Z.meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        have nn : 0 ≤ rate (succeeds r B q (Z.choose ω)) :=
          div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => flag_nn _)
            (by positivity)) (by positivity)
        rw [Real.norm_of_nonneg nn]
        exact (e ω).trans (G.bounded _))
    simpa [Mixed.probability] using integral_mono hi (integrable_const (μ := Z.μ) (G.V q)) e
  obtain ⟨x,hx,_⟩ := lower 0 (G.zero q)
  exact le_antisymm (csSup_le ⟨x,hx⟩ upper')
    (csSup_le ⟨0,G.zero q⟩ (fun p hp => by
      obtain ⟨z,hz,le⟩ := lower p hp
      exact le.trans (le_csSup ⟨G.V q,upper'⟩ hz)))

theorem cost_eq (hn : 4 ≤ n) (δ : ℝ) :
    star n r B δ = (game r B hn).star δ := by
  simp only [star,value_eq hn,Game.star,Game.meets]

theorem least (hn : 4 ≤ n) {δ : ℝ} (hd : 0 ≤ δ) :
    IsLeast {q | q ≤ B.B ∧ V n r B B.B - δ ≤ V n r B q} (star n r B δ) := by
  simp only [cost_eq hn,value_eq hn]
  exact (game r B hn).least hd

end OneMax.Local.Online
