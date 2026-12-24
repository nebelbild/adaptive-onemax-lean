import OneMax.Local.Dual

namespace OneMax.Local
namespace Certificate
open Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def route : List (Idx × ℕ) :=
  [(2,8), (11,2), (15,128), (10,2), (9,1), (14,8), (12,1), (13,32),
   (8,4096), (1,8192), (5,8), (7,128), (6,32), (3,1024), (4,1),
   (18,32), (21,128), (22,8), (20,1), (31,2048), (19,2), (17,4), (23,32),
   (26,16), (24,8), (30,16), (28,2), (29,8), (27,1), (25,64), (16,0)]

def way (b : Bool) (s : Idx × ℕ) := if b then raw s.1 ^^^ s.2 else raw s.1

def cost (b : Bool) (x : ℕ) : List (Idx × ℕ) → ℕ
  | [] => 0
  | s :: t => hd x (way b s) 80 + (hd (way b s) (raw s.1) 80 + cost b (way b s) t)

def short (s : Idx × ℕ) : Prop := hd (way true s) (raw s.1) 80 ≤ 1

instance (s : Idx × ℕ) : Decidable (short s) := inferInstanceAs (Decidable (_ ≤ (1:ℕ)))

lemma witness : (∀ i : Idx, i ≠ 0 → i ∈ route.map Prod.fst) ∧
    (∀ s ∈ route, short s) ∧ cost false 0 route = 749 ∧ cost true 0 route = 719 := by
  decide +kernel

lemma run (b : Bool) (l : List (Idx × ℕ)) (ok : ∀ s ∈ l, short s) (x : ℕ) :
    ∃ S, Walk b (word x) (cost b x l) S ∧ ∀ i ∈ l.map Prod.fst, mask i ∈ S := by
  induction l generalizing x with
  | nil => exact ⟨_, .done _, by simp⟩
  | cons s t ih =>
    obtain ⟨S,w,h⟩ := ih (fun a ha => ok a (by simp [ha])) (way b s)
    have near : hd (way b s) (raw s.1) 80 ≤ 1 := by
      cases b
      · rw [hd_eq, show way false s = raw s.1 by rfl, same_dist.mpr rfl]; decide
      exact ok s (by simp)
    have detour : ∃ U, Walk b (word (way b s)) (hd (way b s) (raw s.1) 80 +
        cost b (way b s) t) U ∧ mask s.1 ∈ U ∧ S ⊆ U := by
      by_cases e : hd (way b s) (raw s.1) 80 = 0
      · rw [e, zero_add]
        rw [hd_eq, same_dist] at e
        exact ⟨_, w, by rw [mask, ← e]; exact w.mem, Subset.rfl⟩
      have hb : b = true := by
        cases b
        · exact (e ((hd_eq _ _).trans (same_dist.mpr rfl))).elim
        rfl
      have eq : hd (way b s) (raw s.1) 80 = 1 := by omega
      rw [eq, add_comm]
      rw [hd_eq] at eq
      exact ⟨_, .step eq (.inr ⟨hb,rfl⟩) w, by simp [mask],
        (subset_insert _ _).trans (subset_insert _ _)⟩
    obtain ⟨U,wu,hu,hsub⟩ := detour
    obtain ⟨T,ht,wt⟩ := wu.prepend (word x)
    rw [cost, hd_eq]
    refine ⟨T,wt,?_⟩
    intro i hi
    rw [List.map_cons, List.mem_cons] at hi
    rcases hi with rfl|hi
    · exact ht hu
    exact ht (hsub (h i hi))

def feasible (b : Bool) (l : ℕ) :=
  ∃ S, Walk b (zeroBits 80) l S ∧ ∀ i, mask i ∈ S

theorem optimum (b : Bool) : IsLeast {l | feasible b l} (if b then 719 else 749) := by
  obtain ⟨all,ok,acc,rej⟩ := witness
  have origin : word 0 = zeroBits 80 := by
    funext j; simp [word, digit, zeroBits]
  have zero : mask 0 = zeroBits 80 := origin
  constructor
  · obtain ⟨S,w,h⟩ := run b route ok 0
    rw [origin, show cost b 0 route = (if b then 719 else 749) by cases b; exact acc; exact rej] at w
    refine ⟨S,w,fun i => ?_⟩
    by_cases e : i = 0
    · rw [e, zero]; exact w.mem
    exact h i (all i e)
  · rintro l ⟨S,w,hs⟩
    have hl := lower w 0 rest (notMem_erase _ _) (fun i hi he =>
      (mem_erase.mp hi).1 (distinct (he.trans zero.symm))) (fun i _ => hs i)
    rw [start.1, same_dist.mpr zero, slack, start.2] at hl
    cases b <;> simp at * <;> omega

/-- Proposition 10. Minimum tour lengths for the prescribed 80-bit masks. -/
theorem prescribed_masks : IsLeast {l | feasible false l} 749 ∧
    IsLeast {l | feasible true l} 719 := ⟨optimum false, optimum true⟩

end Certificate
end OneMax.Local
