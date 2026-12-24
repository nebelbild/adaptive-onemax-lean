import OneMax.Local.Pay

noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical
variable {n q : ℕ} {B : Caps}

/-- At budget n, prefix measurements give a counting certificate covering the greedy
baseline's successes. -/
theorem sweep_record (hn : 0 < n) (hb : B.allows n) :
    Nonempty (Replay (univ : Finset (Bits n)) n 1 (B.M n) (B.H n)) := by
  let e := Equiv.refl (Fin n)
  let o := zeroBits n
  let A : Script (univ : Finset (Bits n)) n := .fixed (fun i => pref e o i.val)
  apply A.records
  · intro x y h
    have same (i : ℕ) (hi : i < n) :
        score (pref e o i) x.val = score (pref e o i) y.val := congrFun h ⟨i,hi⟩
    have ends (z : Bits n) : score (pref e o n) z + score (pref e o 0) z = n := by
      rw [score,score,← sum_add_distrib]
      trans ∑ _ : Fin n, (1:ℤ)
      · apply sum_congr rfl
        intro i _
        cases hz : z i <;> simp [pref,o,zeroBits]
      simp
    have all (i : ℕ) (hi : i ≤ n) : score (pref e o i) x.val = score (pref e o i) y.val := by
      rcases hi.eq_or_lt with rfl|h'
      · have a := ends x.val
        have b := ends y.val
        have d := same 0 hn
        omega
      exact same i h'
    apply Subtype.ext
    funext i
    have h₁ := single e o i x.val
    rw [all _ (e.symm i).isLt, same _ (e.symm i).isLt, single] at h₁
    cases hx : x.val i <;> cases hy : y.val i <;> simp_all only [o,zeroBits,
      Bool.false_eq_true,if_true,if_false,reduceCtorEq]
  intro z
  obtain ⟨W,hW,hw⟩ := store_all e o
  exact ⟨n,le_min hb.1 (le_min hb.2 (by omega)),W,hW,fun _ => hw _⟩

theorem void_record : Nonempty (Replay (∅ : Finset (Bits n)) q 1 (B.M n) (B.H n)) := by
  apply (Script.fixed (fun _ => zeroBits n)).records
  · exact fun x => (notMem_empty _ x.property).elim
  exact fun x => (notMem_empty _ x.property).elim

end OneMax.Local
