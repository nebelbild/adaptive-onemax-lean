import OneMax.Local.Average

namespace OneMax.Local
open Finset

private lemma central (n : ℕ) :
    n.centralBinom^2*(n+1) ≤ (2^(2*n))^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    calc
      _ = ((n+1)*(n+1).centralBinom)^2*(n+2) := by ring
      _ = n.centralBinom^2 * (4*(2*n+1)^2*(n+2)) := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ n.centralBinom^2 * (16*(n+1)^3) := by
        apply Nat.mul_le_mul_left; nlinarith
      _ = n.centralBinom^2*(n+1) * (16*(n+1)^2) := by ring
      _ ≤ (2^(2*n))^2 * (16*(n+1)^2) := by gcongr
      _ = _ := by rw [Nat.mul_add, pow_add]; ring

theorem small_atom (n k : ℕ) : (n.choose k)^2*(n+1) ≤ 2*(2^n)^2 := by
  have ht := central (n/2)
  generalize he : n/2 = m at *
  have cases' : n = 2*m ∨ n = 2*m+1 := by omega
  rcases cases' with rfl|rfl
  · calc
      _ ≤ m.centralBinom^2*(2*(m+1)) := by gcongr; exact Nat.choose_le_centralBinom _ _; omega
      _ ≤ _ := by linarith
  have hc : (2*m+1).choose k ≤ 2*m.centralBinom := by
    cases k with
    | zero => simp; have := Nat.centralBinom_pos m; omega
    | succ r =>
      rw [Nat.choose_succ_succ]
      linarith [Nat.choose_le_centralBinom r m,Nat.choose_le_centralBinom (r+1) m]
  calc
    _ ≤ (2*m.centralBinom)^2*(2*m+1+1) := by gcongr
    _ ≤ _ := by rw [pow_succ 2 (2*m)]; linarith

end OneMax.Local
