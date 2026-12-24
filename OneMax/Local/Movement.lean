import OneMax.Local.UniformRate
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n q : ℕ}

lemma score_range (x z : Bits n) : 0 ≤ score x z ∧ score x z ≤ n := by
  rw [score, sum_boole]
  exact ⟨by positivity, by exact_mod_cast (card_filter_le ..).trans_eq (Fintype.card_fin n)⟩

lemma jump {x y : Bits n} (z : Bits n) (h : dist x y = 1) :
    score y z - score x z = 1 - 2*(if score y z < score x z then 1 else 0) := by
  rw [dist_card,card_eq_one] at h
  obtain ⟨i,hi⟩ := h
  have ne : x i ≠ y i := (mem_filter.mp (show i ∈ diff x y by simp [hi])).2
  have away (j : Fin n) (hj : j ≠ i) : x j = y j := by
    by_contra h'
    have he : j ∈ diff x y := mem_filter.mpr ⟨mem_univ _,h'⟩
    exact hj (mem_singleton.mp (hi ▸ he))
  have hv : score y z - score x z = 1 ∨ score y z - score x z = -1 := by
    rw [score,score,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
    · cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all
    intro j _ hj
    simp [away j hj]
  split <;> omega

/-- Time counts accepted flips. A rejected child stays one flip from its
parent at birth, regardless of when the algorithm requests its score. -/
structure Path (z : Bits n) (B : Caps) (X : Fin q → Bits n) where
  steps : ℕ
  parent : ℕ → Bits n
  bound : steps ≤ B.B ∧ steps ≤ B.P
  init : parent 0 = zeroBits n
  unit : ∀ i < steps, dist (parent (i+1)) (parent i) = 1
  loss : ((range steps).filter fun i => score (parent (i+1)) z < score (parent i) z).card ≤ B.w
  born : Fin q → ℕ
  time : ∀ i, born i ≤ steps
  adj : ∀ i, dist (X i) (parent (born i)) ≤ 1

namespace Path
variable {z : Bits n} {B : Caps} {X : Fin q → Bits n} (p : Path z B X)

def losses := ((range p.steps).filter fun i =>
    score (p.parent (i+1)) z < score (p.parent i) z).card

theorem changes :
    (p.steps:ℤ) - 2*p.losses = score (p.parent p.steps) z - score (zeroBits n) z := by
  have e := sum_congr (s₁ := range p.steps) rfl
    (fun i hi => jump z ((symm_dist _ _).trans (p.unit i (mem_range.mp hi))))
  rw [sum_range_sub (fun i => score (p.parent i) z),p.init,sum_sub_distrib,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,mul_one,sum_boole] at e
  exact e.symm

theorem length : p.steps ≤ B.M n := by
  apply le_min p.bound.1 (le_min p.bound.2 _)
  have h := p.changes
  have a := (score_range (p.parent p.steps) z).2
  have b := (score_range (zeroBits n) z).1
  have w : p.losses ≤ B.w := p.loss
  omega

theorem segment (a b : ℕ) (h : a ≤ b) (hb : b ≤ p.steps) :
    dist (p.parent b) (p.parent a) ≤ b-a := by
  induction b with
  | zero => rw [Nat.eq_zero_of_le_zero h, same_dist.mpr rfl]
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · rw [same_dist.mpr rfl]; omega
    apply (triangle _ (p.parent i) _).trans
    rw [p.unit i hb]
    have := ih (by omega) (by omega)
    omega

def archive : Archive X 1 (B.M n) where
  birth := p.born
  parent i := p.parent (p.born i)
  cap i := (p.time i).trans p.length
  start i := by simpa [p.init] using p.segment 0 (p.born i) (Nat.zero_le _) (p.time i)
  path i j h := p.segment _ _ h (p.time j)
  out := p.adj

end Path
end OneMax.Local
