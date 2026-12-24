import OneMax.Online.Value

noncomputable section
namespace OneMax.Local.Online
open Finset MeasureTheory
open scoped Classical
variable {n q : ℕ} {r : Rule} {B : Caps}

/-- Resolve score queries at `z` and keep the movements on every site branch. -/
def Program.moves (z : Bits n) (p : Program n) : Program n :=
  Program.rec (motive := fun _ => Program n)
    (fun _ => .stop (zeroBits n))
    (fun x _ k => k (score x z))
    (fun _ k => .take k)
    (fun i _ k => .offer i k) p

/-- The movement tree hits each target on which the original program succeeds. -/
theorem Program.erase (p : Program n) (z : Bits n) (h : Bool) (x y : Bits n)
    (G : Finset (Bits n)) (a d q : ℕ) {b : ℕ} (v : Sites n b)
    (o : zeroBits n ∈ G) (ok : p.outcome r h z x y G a d q v ≠ none) :
    let t := (p.moves z).outcome r true z x y G a d 0 v
    t ≠ none ∧ (p.outcome r h z x y G a d q v = some true → t = some true) := by
  induction p generalizing b x y G a d q with
  | stop u =>
    by_cases hz : z ∈ G
    · simp [moves,outcome,live,hz]
    by_cases mem : u ∈ G
    · have ne : u ≠ z := by rintro rfl; contradiction
      simp [moves,outcome,live,hz,o,mem,ne]
    simp [outcome,live,hz,mem] at ok
  | pay u k ih =>
    by_cases hz : z ∈ G
    · simp only [moves]
      simp [ended _ _ _ _ (show ¬live true G z by simp [live,hz])]
    by_cases e : u ∈ G ∧ 0 < q
    · simp only [outcome,if_pos (show live h G z from .inr hz),if_pos e,moves] at ok ⊢
      exact ih _ x y G a d _ v o ok
    simp [outcome,live,hz,e] at ok
  | take k ih =>
    by_cases hz : z ∈ G
    · simp [moves,outcome,live,hz]
    by_cases e : x ≠ y ∧ 0 < a ∧ cost x y z ≤ d
    · simp only [moves,outcome,if_pos (show live h G z from .inr hz),
        if_pos (show live true G z from .inr hz),if_pos e] at ok ⊢
      exact ih y y G _ _ q v o ok
    simp [outcome,live,hz,e] at ok
  | offer i k ih =>
    by_cases hz : z ∈ G
    · simp [moves,outcome,live,hz]
    cases b with
    | zero => simp [outcome,live,hz] at ok
    | succ b =>
      simp only [moves,outcome,if_pos (show live h G z from .inr hz),
        if_pos (show live true G z from .inr hz)] at ok ⊢
      exact ih (v 0) _ _ _ _ _ _ _ (mem_insert_of_mem o) ok

/-- In a score-free walk, first-visit ranks distinguish the targets hit. -/
theorem blind_card {W : Bits n → Sites n B.B → Prop}
    (A : Plays r {B with hit := true} 0 W) (v : Sites n B.B) :
    (univ.filter fun z => W z v).card ≤ B.K n := by
  obtain ⟨R⟩ := A.replay v
  have inj : Function.Injective R.label := by
    intro x y e
    apply Subtype.ext
    have t : (fun i => score (R.paid x i) x.val) = fun i => score (R.paid y i) y.val :=
      funext fun i => Fin.elim0 i
    exact (R.correct x).symm.trans (by rw [e,t,R.correct])
  simpa only [Fintype.card_coe,Fintype.card_fin,Caps.H,if_true,Caps.K,Caps.M] using Fintype.card_le_of_injective _ inj

/-- For each private tape, one score-free walk must hit every target that
    the original program solves on the corresponding site sequence. -/
def Covered (A : Mixed n r B q) :=
  ∀ w, Plays r {B with hit := true} 0 (succeeds r B q (A.choose w))

theorem fixed_moves [NeZero n] (A : Mixed n r B q)
    (blind : ∀ w z t, (A.choose w).moves z = (A.choose w).moves t) : Covered A := by
  intro w
  have aux (z) (v : Sites n B.B) := Program.erase _ z B.hit _ _ _ _ _ _ v
    (mem_singleton_self _) (r := r) (A.valid w z v)
  apply correspondence.mpr
  refine ⟨(A.choose w).moves (zeroBits n),?_,?_⟩
  · intro z v
    rw [blind w _ z]
    exact (aux z v).1
  intro z v
  rw [blind w _ z]
  exact (aux z v).2

attribute [local instance] Mixed.space Mixed.prob

/-- Proposition 3, with automatic termination and arbitrary score-dependent output. -/
theorem no_feedback [NeZero n] (A : Mixed n r B q) (h : Covered A) :
    A.probability ≤ (B.K n : ℝ) / 2^n := by
  let f := fun w => rate (succeeds r B q (A.choose w))
  have hle (w) : f w ≤ (B.K n : ℝ) / 2^n := by
    unfold f rate
    rw [avg_swap]
    apply avg_bound
    intro v
    simp only [avg,flag,sum_boole,bits_card,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast blind_card (h w) v) (by positivity)
  have hi : Integrable f A.μ :=
    (integrable_const ((B.K n : ℝ) / 2^n)).mono' A.meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        have nn : 0 ≤ f w := div_nonneg (sum_nonneg fun _ _ =>
          div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity)) (by positivity)
        rw [Real.norm_of_nonneg nn]; exact hle w)
  simpa [Mixed.probability,f] using integral_mono hi
    (integrable_const (μ := A.μ) ((B.K n : ℝ) / 2^n)) hle

end OneMax.Local.Online
