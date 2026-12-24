import OneMax.Local.Crowding
import OneMax.Counting

noncomputable section
namespace OneMax.Local.Panels
open Finset Real
open scoped Classical
variable {n L N T s k : ℕ}

lemma fraction (hk : k ≤ s) (hn : 0 < n) (small : 2*s ≤ n) :
    ((k*L).choose s : ℝ) ≤ (2*s*L/n : ℝ)^s * n.choose s := by
  have le : n ≤ 2*(n+1-s) := by omega
  calc
    _ ≤ ((k*L:ℕ) : ℝ)^s / s.factorial := Nat.choose_le_pow_div s _
    _ ≤ (2*s*L/n:ℝ)^s * (((n+1-s:ℕ):ℝ)^s / s.factorial) := by
      rw [← mul_div_assoc,← mul_pow]
      gcongr
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      push_cast
      calc
        _ ≤ (s:ℝ)*L*(2*(↑(n+1-s:ℕ):ℝ)) := by gcongr; exact_mod_cast le
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.pow_le_choose s n) (by positivity)

lemma collision [NeZero n] (S : Finset (Fin n)) (h : S.card = s)
    (hs : 2 ≤ s) (hl : 0 < L) (hN : n ≤ N*L) (hu : N*L ≤ 2*n)
    (small : 2*s ≤ n) (few : s*L ≤ n) :
    prob T L S ^ 2 ≤ (24*exp 1*s*L/n : ℝ)^s := by
  let k := s / 2
  have hk : 0 < k := by unfold k; omega
  have h₁ : 2*k ≤ s := by unfold k; omega
  have h₂ : s ≤ 3*k := by unfold k; omega
  have kn : k ≤ N := le_of_mul_le_mul_right
    ((Nat.mul_le_mul_right L (show k ≤ s by omega)).trans (few.trans hN)) hl
  have hn := NeZero.pos n
  have xs : 0 < s := by omega
  let a : ℝ := 6*exp 1*n/(s*L)
  let b : ℝ := 2*s*L/n
  have hl' : (0:ℝ) < L := by positivity
  have bound : exp 1*N/k ≤ a := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = exp 1*(N*L)*(s:ℝ) := by ring
      _ ≤ exp 1*(2*n)*(3*k:ℝ) := by
        have hu' : (N:ℝ)*L ≤ 2*n := by exact_mod_cast hu
        have hs' : (s:ℝ) ≤ 3*k := by exact_mod_cast h₂
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu' (by positivity)) hs' (by positivity) (by positivity)
      _ = _ := by ring
  have a1 : 1 ≤ a := by
    unfold a
    apply (one_le_div (by positivity)).mpr
    have hj : (s:ℝ)*L ≤ n := by exact_mod_cast few
    nlinarith [Real.add_one_le_exp (1:ℝ)]
  have cpos : (0:ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (show s ≤ n by omega)
  have p : prob T L S ≤ a^k * b^s := by
    apply le_of_mul_le_mul_left _ cpos
    apply (average_count S h hl hN kn rfl).trans
    rw [show (n.choose s:ℝ)*(a^k*b^s) = a^k*(b^s*n.choose s) by ring]
    exact mul_le_mul ((choose_exp N k hk).trans (by gcongr))
      (fraction (by omega) hn small) (by positivity) (by unfold a; positivity)
  have pn : 0 ≤ prob T L S :=
    div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity)
  calc
    _ ≤ (a^k*b^s)^2 := by gcongr
    _ = a^(2*k)*(b^2)^s := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k,Nat.mul_comm s,pow_mul (b) 2]
    _ ≤ a^s*(b^2)^s := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 h₁) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; unfold a b; field_simp; ring

def scale : ℝ := exp 1 * (24 * exp 1)^3

lemma six [NeZero n] (S : Finset (Fin n)) (h : S.card = s)
    (hs : 2 ≤ s) (hl : 0 < L) (hN : n ≤ N*L) (hu : N*L ≤ 2*n)
    (small : 2*s ≤ n) (few : s*L ≤ n) (size : 8*scale*s*L^3 ≤ (n:ℝ)) :
    (n.choose s : ℝ) * prob T L S ^ 6 ≤ 1/(4*(n:ℝ)^2) := by
  have hn := NeZero.pos n
  have xs : 0 < s := by omega
  have le := collision (T := T) S h hs hl hN hu small few
  have pow : (s:ℝ) ≤ 2^s := by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le
  have one : (s:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show s ≤ n by omega))
  calc
    _ ≤ (exp 1*n/s)^s * ((24*exp 1*s*L/n)^s)^3 := by
      rw [show 6 = 2*3 from rfl,pow_mul]
      exact mul_le_mul (choose_exp n s xs) (by gcongr) (by positivity) (by positivity)
    _ = (scale*s^2*L^3/n^2)^s := by
      rw [← pow_mul,Nat.mul_comm s,pow_mul,← mul_pow]
      congr 1; unfold scale; field_simp
    _ ≤ (1/8*((s:ℝ)/n))^s := by
      have sp : 0 < scale := by unfold scale; positivity
      gcongr
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg s)]
    _ ≤ (1/8)^s * ((s:ℝ)/n)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) one hs) (by positivity)
    _ ≤ (1/8)^s * ((2:ℝ)^s/n)^2 := by gcongr
    _ = (1/2)^s / (n:ℝ)^2 := by
      rw [div_pow (2^s:ℝ),← mul_div_assoc,← pow_mul,Nat.mul_comm s,pow_mul,← mul_pow]; norm_num
    _ ≤ _ := by
      rw [show (1:ℝ)/(4*n^2) = 1/4/n^2 by ring]
      gcongr
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hs).trans (by norm_num)

end OneMax.Local.Panels
