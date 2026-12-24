import OneMax.Transcript

/-! OneMax as an adaptive affine query problem. -/

noncomputable section
namespace OneMax
open Finset Real

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Policy (n : ℕ) := List ℤ → Option (Bits n)

variable {n : ℕ}

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

def score (x z : Bits n) : ℤ := ∑ j, if x j = z j then 1 else 0

theorem perfect (x z : Bits n) : score x z = n ↔ x = z := by
  unfold score
  rw [sum_boole, Nat.cast_inj]
  conv_lhs => rhs; rw [← Fintype.card_fin n, ← card_univ]
  rw [card_filter_eq_iff]
  simp [funext_iff]

def bitsReal (z : Bits n) : Vec n := fun j => if z j then 1 else 0
def centre (n : ℕ) : Vec n := fun _ => 1/2

lemma radius (z : Bits n) :
    (∑ j, (bitsReal z j - centre n j) ^ 2) ≤ (√(n : ℝ) / 2) ^ 2 := by
  have eq (j : Fin n) : (bitsReal z j - centre n j) ^ 2 = 1/4 := by
    cases hj : z j <;> norm_num [bitsReal, centre, hj]
  simp only [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_eq (by ring)

/-- A policy returning `none` stops. Zero affine queries pad the transcript after
that step. -/
def ask (A : Policy n) (h : List ℤ) : Option (Bits n) :=
  if ∀ i : Fin h.length, (A (h.take i.val)).isSome then A h else none

def oracle (A : Policy n) : Tree (Bits n) n where
  row h := match ask A h with
    | none => 0
    | some x => fun j => if x j then 1 else -1
  bias h := match ask A h with
    | none => 0
    | some x => ∑ j, if x j then 0 else 1
  answer h z := match ask A h with
    | none => 0
    | some x => score x z

theorem affine (A : Policy n) (q : ℕ) : (oracle A).valid bitsReal n q := by
  intro z i _
  let h := (oracle A).history z i
  change (∑ j, (oracle A).row h j ^ 2) ≤ (n : ℝ) ∧
    ((oracle A).answer h z : ℝ) = (oracle A).bias h + ∑ j, (oracle A).row h j * bitsReal z j
  cases e : ask A h with
  | none => simp [oracle, e]
  | some x =>
    constructor
    · have unit (j : Fin n) : ((oracle A).row h j) ^ 2 = 1 := by
        cases hx : x j <;> norm_num [oracle, e, hx]
      simp [unit]
    · simp only [oracle, e, score, Int.cast_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      cases hx : x j <;> cases hz : z j <;> norm_num [bitsReal, hx, hz]

def Hit (A : Policy n) (z : Bits n) (q : ℕ) : Prop :=
  ∃ i < q, ask A ((oracle A).history z i) = some z

lemma hit_mono {A : Policy n} {z : Bits n} {p q : ℕ} (hp : Hit A z p) (h : p ≤ q) :
    Hit A z q := by
  obtain ⟨i, hi, he⟩ := hp
  exact ⟨i, hi.trans_le h, he⟩

lemma prefix_answer {A : Policy n} {x y : Bits n} {i q : ℕ} (hi : i < q)
    (he : (oracle A).history x q = (oracle A).history y q) :
    (oracle A).history x i = (oracle A).history y i ∧
    (oracle A).answer ((oracle A).history x i) x =
      (oracle A).answer ((oracle A).history y i) y := by
  have len (z : Bits n) (k : ℕ) : ((oracle A).history z k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [Tree.history, ih]
  induction q with
  | zero => omega
  | succ q ih =>
    simp only [Tree.history] at he
    obtain ⟨hp, ha⟩ := List.append_inj he ((len x q).trans (len y q).symm)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact ⟨hp, by simpa using ha⟩
    exact ih hl hp

/-- A transcript containing a hit determines a unique target. -/
theorem identifies {A : Policy n} {x y : Bits n} {q : ℕ} (hx : Hit A x q)
    (he : (oracle A).history x q = (oracle A).history y q) : x = y := by
  obtain ⟨i, hi, hit⟩ := hx
  obtain ⟨hp, ha⟩ := prefix_answer hi he
  rw [← hp] at ha
  unfold oracle at hit ha
  simp only [hit] at ha
  exact (perfect x y).mp (ha.symm.trans ((perfect x x).mpr rfl))

def cap (n q : ℕ) : ℕ :=
  2 ^ q * (q + ⌊((n : ℝ) * √(q : ℝ) + q) / 2⌋₊).choose q

theorem cap_eq (n q : ℕ) :
    cap n q = 2 ^ q * (q + budget (√(n : ℝ) / 2) n q).choose q := by
  have h : √(n : ℝ) / 2 * √((q : ℝ) * n) + q / 2 = ((n : ℝ) * √(q : ℝ) + q) / 2 := by
    rw [Real.sqrt_mul (Nat.cast_nonneg q)]
    linear_combination √(q : ℝ) / 2 * Real.sq_sqrt (Nat.cast_nonneg n)
  simp only [budget, cap, h]

theorem cap_exp (n : ℕ) {q : ℕ} (hq : 0 < q) :
    (cap n q : ℝ) ≤ (exp 1 * (3 + n / √(q : ℝ))) ^ q := by
  rw [cap_eq]
  have h : 2 * (√(n : ℝ) / 2) * √((n : ℝ) / q) = n / √(q : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg n)]
    linear_combination Real.sq_sqrt (Nat.cast_nonneg n) / √(q : ℝ)
  rw [← h]
  exact transcripts_exp hq (by positivity) (by positivity)

open scoped Classical in
theorem hits_per_tape (A : Policy n) (q : ℕ) :
    (univ.filter fun z => Hit A z q).card ≤ cap n q := by
  rw [cap_eq]
  apply le_trans _ ((oracle A).transcripts (by positivity) (by positivity) radius (affine A q))
  apply card_le_card_of_injOn (fun z => (oracle A).history z q)
  · exact fun z _ => mem_image.mpr ⟨z, mem_univ _, rfl⟩
  · exact fun _ hx _ _ he => identifies (mem_filter.mp hx).2 he

end OneMax
