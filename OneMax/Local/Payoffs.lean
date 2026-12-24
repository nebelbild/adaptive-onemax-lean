import OneMax.Local.Trials
import OneMax.Local.Sweep

noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical
variable {n q : ℕ} {B : Caps}

def steady (r : Rule) (n : ℕ) (B : Caps) : ℝ :=
  match r with
  | .chosen => avg fun z : Bits n => flag (known univ z = z)
  | .uniform => avg fun v : Sites n B.B => avg fun z : Bits n => flag (known (seen v) z = z)

theorem steady_bounds (hn : 0 < n) (r : Rule) (B : Caps) :
    baseline r n B ≤ steady r n B ∧ steady r n B ≤ 1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  cases r with
  | chosen => simp [steady,baseline,baseline_finished,flag,avg_eq]
  | uniform =>
    refine ⟨avg_le ?_,avg_bound (fun _ => avg_bound (fun _ => flag_le _))⟩
    intro v
    by_cases h : covers v
    · have hv : seen v = univ := eq_univ_of_forall h
      simp [hv,baseline_finished,h,flag,avg_eq]
    rw [flag_no h]
    exact div_nonneg (sum_nonneg (fun _ _ => flag_nn _)) (by positivity)

namespace Plan
variable (P : Plan n)

/-- The procedure returns the stored origin when a window misses a site. -/
def output (z : Bits n) (w : P.Input) : Bits n :=
  if covers w.2.1 ∧ covers w.2.2.1 ∧ covers w.2.2.2 then P.reply z w else zeroBits n

def payoff := avg (fun z => avg (fun w => flag (P.output z w = z)))

lemma full (z : Bits n) (w : P.Input)
    (h : covers w.2.1 ∧ covers w.2.2.1 ∧ covers w.2.2.2) :
    P.output z w = repaired P.C w.1 P.K P.N P.s w.2.2.1 z := by
  rw [output,if_pos h,reply,settles h.2.2,destination,if_pos ⟨h.1,h.2.1⟩]
  have he : P.start z w = guess P.C w.1 (readings z (zeroBits n) w.1) := by
    rw [start,settles h.1,probes_pay]
  simp only [he]
  unfold repaired
  exact restore _ _ _ (fun t => score (pref _ _ t) z)

lemma earns : P.probability ≤ P.payoff := by
  apply avg_le
  intro z
  apply avg_le
  intro w
  by_cases h : P.wins z w
  · have ho : P.output z w = z := by
      rw [output,if_pos ⟨h.1,h.2.1,h.2.2.1⟩]
      exact P.wins_reply z w h
    exact (flag_le _).trans_eq (flag_eq ho).symm
  rw [flag_no h]
  exact flag_nn _

def good (w : P.Input) := univ.filter fun z => P.output z w = z

lemma ledger (w : P.Input) (ok : P.fits B q) :
    Nonempty (Replay (P.good w) q 1 (B.M n) (B.H n)) := by
  by_cases h : covers w.2.1 ∧ covers w.2.2.1 ∧ covers w.2.2.2
  · have he : P.good w = P.targets w := by
      ext z
      simp [good,targets,wins,h.1,h.2.1,h.2.2,P.full z w h]
    rw [he]
    exact P.record w ok
  apply (Script.fixed (fun _ => zeroBits n)).records
  · intro x y _
    have hx := (mem_filter.mp x.property).2
    have hy := (mem_filter.mp y.property).2
    rw [output,if_neg h] at hx hy
    exact Subtype.ext (hx.symm.trans hy)
  intro x
  exact ⟨0,Nat.zero_le _,_,.done _,fun _ => mem_singleton_self _⟩

end Plan
end OneMax.Local
