import OneMax.Local.Refine
import OneMax.Local.BlockRate
noncomputable section
namespace OneMax.Local
open Finset Real
open scoped Classical

variable {n l j T : ℕ}

/-- The decision depends on the vector of j paid scores. -/
def guess (C : Finset (Bits n)) (w : Tape n l j) (a : Fin j → ℤ) : Bits n :=
  if h : ∃ y ∈ C, readings y (zeroBits n) w = a then h.choose else zeroBits n

def order (v : Sites n T) : Equiv.Perm (Fin n) :=
  if h : covers v then (ordering v h).choose else Equiv.refl _

lemma order_ok (v : Sites n T) (h : covers v) : Available v (order v) := by
  simpa [order,h] using (ordering v h).choose_spec

/-- The certificate counts returns on complete coverage of all three windows. The
parent moves toward the guess, then its complement, then the repaired string. -/
def repaired (C : Finset (Bits n)) (w : Tape n l j) (K N s : ℕ)
    (v : Sites n T) (z : Bits n) : Bits n :=
  let x := guess C w (readings z (zeroBits n) w)
  let e := order v
  refineAt e x K s (coarse e x K N z) (fun t => score (pref e x t) z)

lemma settles {v : Sites n T} (h : covers v) (x y : Bits n) : reset (seen v) x y = y := by
  funext i; exact if_pos (h i)

abbrev Windows (n T : ℕ) := Sites n T × Sites n T × Sites n T

structure Plan (n : ℕ) where
  l : ℕ
  j : ℕ
  T : ℕ
  K : ℕ
  N : ℕ
  s : ℕ
  C : Finset (Bits n)
  hk : 0 < K
  blocks : n ≤ N*K

namespace Plan
variable (P : Plan n)
abbrev Input := Tape n P.l P.j × Windows n P.T

def queries := P.j + (P.N+1) + 2*(P.s*P.K)
def calls := P.j*P.l + 3*P.T
def changes := P.j*P.l + 3*n

def wins (z : Bits n) (w : P.Input) : Prop :=
  covers w.2.1 ∧ covers w.2.2.1 ∧ covers w.2.2.2 ∧
    repaired P.C w.1 P.K P.N P.s w.2.2.1 z = z

def rate (z : Bits n) := avg (fun w : P.Input => flag (P.wins z w))
def probability := avg P.rate

lemma cert (z : Bits n) (hz : z ∈ P.C) (w : P.Input) (good : ¬bad P.C P.s z w.1)
    (h : covers w.2.1) (h' : covers w.2.2.1) (h'' : covers w.2.2.2) : P.wins z w := by
  refine ⟨h,h',h'',?_⟩
  let a := readings z (zeroBits n) w.1
  have hit : ∃ y ∈ P.C, readings y (zeroBits n) w.1 = a := ⟨z,hz,rfl⟩
  have near : dist (guess P.C w.1 a) z ≤ P.s := by
    rw [guess,dif_pos hit,symm_dist]
    apply le_of_not_gt
    intro far'
    exact good ⟨_,hit.choose_spec.1,far'.le,hit.choose_spec.2.symm⟩
  exact repair _ _ P.hk P.blocks _ _ near

lemma finite [NeZero n] (hl : P.l ≤ n) (ht : 3*n*log n ≤ (P.T:ℝ))
    {p : ℝ} (hp : 0 ≤ p) (gap : 16*(n:ℝ) ≤ p^2 * P.s * (P.l+1 : ℝ))
    {z : Bits n} (hz : z ∈ P.C) :
    1 - (P.C.card*p^P.j + 3/(n:ℝ)^2) ≤ P.rate z := by
  have hcov := cover_square ht
  have hfar := far (j := P.j) P.C P.s z hl hp gap
  let fail := fun w : Sites n P.T => flag (¬ covers w)
  let E := fun w : P.Input => 1 - (flag (bad P.C P.s z w.1) +
    fail w.2.1 + fail w.2.2.1 + fail w.2.2.2)
  have h : avg E ≤ P.rate z := by
    apply avg_le
    intro w
    have nz := flag_nn (P.wins z w)
    have a := flag_nn (bad P.C P.s z w.1)
    have a₁ := flag_nn (¬covers w.2.1)
    have a₂ := flag_nn (¬covers w.2.2.1)
    have a₃ := flag_nn (¬covers w.2.2.2)
    unfold E fail
    by_cases g : bad P.C P.s z w.1
    · linarith [flag_eq g]
    by_cases h₁ : covers w.2.1
    · by_cases h₂ : covers w.2.2.1
      · by_cases h₃ : covers w.2.2.2
        · linarith [flag_eq (P.cert z hz w g h₁ h₂ h₃)]
        linarith [flag_eq h₃]
      linarith [flag_eq h₂]
    linarith [flag_eq h₁]
  apply le_trans _ h
  unfold E
  rw [avg_sub,avg_eq,avg_add,avg_add,avg_add]
  simp only [fail, avg_prod, avg_eq]
  rw [show (3:ℝ)/n^2 = 3*(1/n^2) by ring]
  linarith

lemma mass {r : ℝ} (hr : ∀ z ∈ P.C, r ≤ P.rate z) :
    (P.C.card:ℝ)*r/2^n ≤ P.probability := by
  have h : (∑ _ ∈ P.C, r) ≤ ∑ z, P.rate z :=
    (sum_le_sum hr).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity))
  rw [sum_const,nsmul_eq_mul] at h
  unfold probability avg
  rw [bits_card,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right h (by positivity)

end Plan
end OneMax.Local
