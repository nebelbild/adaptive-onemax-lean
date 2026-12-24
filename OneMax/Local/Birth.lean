import OneMax.Local.Scales
import OneMax.Local.Volume
import OneMax.Adaptive

noncomputable section
namespace OneMax.Local
open Finset Real
open scoped RealInnerProductSpace

variable {n q H : ℕ}
abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin n)
def row (x : Bits n) : Plane n := WithLp.toLp 2 (bitsReal x)
def centered (z : Bits n) : Plane n := WithLp.toLp 2 fun i => bitsReal z i - 1/2
def overlap (x z : Bits n) : ℤ := ∑ i, if x i && z i then 1 else 0
def zeroBits (n : ℕ) : Bits n := fun _ => false
def dist (x y : Bits n) : ℕ := ∑ i, if x i = y i then 0 else 1

lemma triangle (x y z : Bits n) : dist x z ≤ dist x y + dist y z := by
  unfold dist; rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp

lemma scored (x z : Bits n) :
    score x z = score (zeroBits n) z + 2*overlap x z - overlap x x := by
  unfold score overlap
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hz : z i <;> norm_num [zeroBits, hx, hz]

lemma bias (x z : Bits n) :
    (overlap x z:ℝ) - ⟪row x,centered z⟫ = overlap x x / (2:ℝ) := by
  simp only [overlap, Int.cast_sum, PiLp.inner_apply, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  change (_:ℝ) - ⟪bitsReal x i, bitsReal z i - 1/2⟫ = _
  cases hx : x i <;> cases hz : z i <;> norm_num [bitsReal, hx, hz, RCLike.inner_apply]

lemma row_dist (x y : Bits n) : ‖row x - row y‖^2 = (dist x y:ℝ) := by
  simp only [EuclideanSpace.norm_sq_eq, dist, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  change ‖bitsReal x i - bitsReal y i‖^2 = _
  cases hx : x i <;> cases hy : y i <;> norm_num [bitsReal, hx, hy]

lemma row_norm (x : Bits n) : ‖row x‖^2 ≤ n := by
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      change ‖bitsReal x i‖^2 ≤ _
      cases hx : x i <;> norm_num [bitsReal, hx]
    _ = _ := by simp

lemma centered_norm (z : Bits n) : ‖centered z‖^2 ≤ (n:ℝ)/4 := by
  rw [EuclideanSpace.norm_sq_eq]
  trans ∑ _ : Fin n, (1:ℝ)/4
  · apply sum_le_sum
    intro i _
    change ‖bitsReal z i - 1/2‖^2 ≤ _
    cases hz : z i <;> norm_num [bitsReal, hz]
  simp; linarith

/-- The point scored at payment i lies within radius r of the parent at cumulative
movement `birth i`. -/
structure Archive (X : Fin q → Bits n) (r M : ℕ) where
  birth : Fin q → ℕ
  parent : Fin q → Bits n
  cap : ∀ i, birth i ≤ M
  start : ∀ i, dist (parent i) (zeroBits n) ≤ birth i
  path : ∀ i j, birth i ≤ birth j → dist (parent j) (parent i) ≤ birth j - birth i
  out : ∀ i, dist (X i) (parent i) ≤ r

lemma symm_dist (x y : Bits n) : dist x y = dist y x := by simp [dist, eq_comm]

def jumps {r M : ℕ} {X : Fin q → Bits n} (A : Archive X r M) :
    Jumps (row ∘ X) (2*r) M where
  time i := A.birth i
  cap i := by exact_mod_cast A.cap i
  start i := by
    have h0 : row (zeroBits n) = 0 := by ext j; simp [row, zeroBits, bitsReal]
    change ‖row (X i)‖^2 ≤ _
    rw [← sub_zero (row _), ← h0, row_dist]
    exact_mod_cast (triangle (X i) (A.parent i) (zeroBits n)).trans
      (Nat.add_le_add ((A.out i).trans (by omega : r ≤ 2*r)) (A.start i))
  step i j h := by
    have h' : A.birth i ≤ A.birth j := by exact_mod_cast h
    simp only [Function.comp_apply, row_dist]
    have hh : dist (X j) (X i) ≤ 2*r + (A.birth j - A.birth i) := by
      have t := triangle (X j) (A.parent j) (X i)
      have t' := triangle (A.parent j) (A.parent i) (X i)
      rw [symm_dist (A.parent i) (X i)] at t'
      have := A.path i j h'
      have := A.out i
      have := A.out j
      omega
    rw [← Nat.cast_sub h']
    exact_mod_cast hh


variable {r M : ℕ}

def factor (n q r M : ℕ) : ℝ :=
  (2*π*Real.exp 1 * min (n:ℝ) (2*r+(M:ℝ)/q) * (n/(4*(q:ℝ))+1/12))^((q:ℝ)/2)

/-- For a fixed initial score and hit label, select one target per transcript. -/
theorem birth {α : Type*} [Fintype α] (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (z : α → Bits n) (X : α → Fin q → Bits n)
    (archive : ∀ x, Archive (X x) r M)
    (initial : ∀ x y, score (zeroBits n) (z x) = score (zeroBits n) (z y))
    (predict : ∀ x y i, Prior (fun t j => score (X t j) (z t)) x y i → X x i = X y i)
    (unique : ∀ x y, (∀ j, score (X x j) (z x) = score (X y j) (z y)) → x = y) :
    (Fintype.card α : ℝ) ≤ factor n q r M := by
  let a x i := overlap (X x i) (z x)
  let V x := row ∘ X x
  have replay (x y) (i : Fin q) (h : Prior a x y i) : X x i = X y i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply predict
      intro j hj
      have he := ih j hj fun k hk => h k (hk.trans hj)
      have ha : overlap (X x j) (z x) = overlap (X y j) (z y) := h j hj
      dsimp only
      rw [scored (X x j), scored (X y j), initial x y, ha, he]
  have inj : Function.Injective a := by
    intro x y he
    apply unique
    intro j
    have ha : overlap (X x j) (z x) = overlap (X y j) (z y) := congrFun he j
    rw [scored (X x j), scored (X y j), initial x y, ha, replay x y j (fun k _ => congrFun he k)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold factor
  rw [show (n:ℝ)/(4*q) = (n:ℝ)/4/q by ring]
  apply scales hq (by positivity) (by positivity) (centered ∘ z) V a
    (fun x => scale (V x)) (fun x => centered_norm _) _ (fun _ _ => le_rfl)
    (fun x => volume hn' (by linarith) (by positivity) _ (fun _ => row_norm _) (jumps (archive x))) inj
  intro x y i h
  have ex := replay x y i h
  have ev : V x i = V y i := congrArg row ex
  have ep : past (V x) i = past (V y) i := congrArg (Submodule.span ℝ)
    (Set.image_congr fun j hj => congrArg row (replay x y j fun k hk => h k (hk.trans hj)))
  refine ⟨ev, ?_, ?_⟩
  · simp only [scale, res, ep, ev]
  · dsimp [a,V]
    rw [bias, bias, ex]

end OneMax.Local
