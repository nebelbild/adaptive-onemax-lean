import OneMax.Local.Walk

noncomputable section
namespace OneMax.Local

open Finset
variable {A B : Type} [Fintype A] [Fintype B]

def readMask (m x : A → Bool) : ℤ := ∑ i, if m i && x i then 1 else 0

def Detect (M : B → A → Bool) : Prop :=
  ∀ x y, (∀ i, readMask (M i) x = readMask (M i) y) → x = y

variable [DecidableEq B]

/-- F, G, J₀ in recursive order. -/
def double (M : B → A → Bool) : (B ⊕ B ⊕ Unit) → (A ⊕ A ⊕ B ⊕ Unit) → Bool
  | .inl i => Sum.elim (M i) (Sum.elim (M i) (Sum.elim (fun j => decide (j = i)) (fun _ => false)))
  | .inr (.inl i) =>
      Sum.elim (M i) (Sum.elim (fun j => !(M i j)) (Sum.elim (fun _ => false) (fun _ => true)))
  | .inr (.inr _) => Sum.elim (fun _ => false)
      (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true)))

def bit (x : Bool) : ℤ := if x then 1 else 0

lemma expand (M : B → A → Bool) (i : B) (x : A ⊕ A ⊕ B ⊕ Unit → Bool) :
    readMask (double M (.inl i)) x =
      readMask (M i) (fun j => x (.inl j)) + readMask (M i) (fun j => x (.inr (.inl j))) +
        bit (x (.inr (.inr (.inl i)))) := by
  have eq : (∑ j, (if decide (j = i) && x (.inr (.inr (.inl j))) then 1 else 0 : ℤ)) =
      bit (x (.inr (.inr (.inl i)))) := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [bit]
    · intro j _ h; simp [h]
  simp only [readMask, Fintype.sum_sum_type, double, Sum.elim_inl, Sum.elim_inr,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero, eq, add_zero, add_assoc]

lemma parity (M : B → A → Bool) (i : B) (x : A ⊕ A ⊕ B ⊕ Unit → Bool) :
    readMask (double M (.inl i)) x + readMask (double M (.inr (.inl i))) x -
      readMask (double M (.inr (.inr ()))) x =
      2 * readMask (M i) (fun j => x (.inl j)) + bit (x (.inr (.inr (.inl i)))) := by
  rw [expand]
  have comp : readMask (M i) (fun j => x (.inr (.inl j))) +
      readMask (fun j => !(M i j)) (fun j => x (.inr (.inl j))) =
        readMask (fun _ => true) (fun j : A => x (.inr (.inl j))) := by
    unfold readMask
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases h : M i j <;> simp [h]
  simp only [readMask, Fintype.sum_sum_type, double, Sum.elim_inl, Sum.elim_inr,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero, zero_add] at comp ⊢
  linarith

lemma detect_double (M : B → A → Bool) (h : Detect M) : Detect (double M) := by
  intro x y he
  have part (i : B) :
      x (.inr (.inr (.inl i))) = y (.inr (.inr (.inl i))) ∧
      readMask (M i) (fun j => x (.inl j)) = readMask (M i) (fun j => y (.inl j)) := by
    have e := parity M i x
    rw [he, he, he, parity] at e
    unfold bit at e
    cases hx : x (.inr (.inr (.inl i))) <;> cases hy : y (.inr (.inr (.inl i))) <;>
      simp [hx, hy] at e ⊢ <;> omega
  have eu := h _ _ fun i => (part i).2
  have ev : (fun j => x (.inr (.inl j))) = (fun j => y (.inr (.inl j))) := by
    apply h
    intro i
    have e := he (.inl i)
    rw [expand, expand, (part i).1, (part i).2] at e
    exact add_left_cancel (add_right_cancel e)
  funext j
  rcases j with j|j|j|⟨⟩
  · exact congrFun eu j
  · exact congrFun ev j
  · exact (part j).1
  have e := he (.inr (.inr ()))
  simp only [readMask, Fintype.sum_sum_type, double, Sum.elim_inl, Sum.elim_inr,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero, zero_add, Bool.true_and,
    Fintype.sum_unique, show (default : Unit) = () from rfl] at e
  have e' (j) : x (.inr (.inl j)) = y (.inr (.inl j)) := congrFun ev j
  simp_rw [e'] at e
  cases hx : x (.inr (.inr (.inr ()))) <;> cases hy : y (.inr (.inr (.inr ()))) <;>
    simp [hx, hy] at e ⊢


/-- A block recovers `t * 2^(t - 1)` bits from `2^t - 1` counts. -/
theorem blocks (t : ℕ) :
    ∃ (A B : Type) (_ia : Fintype A) (_ib : Fintype B) (M : B → A → Bool),
      @Fintype.card A _ia = t * 2^(t-1) ∧ @Fintype.card B _ib + 1 = 2^t ∧ @Detect A B _ia M := by
  classical
  induction t with
  | zero =>
    refine ⟨Empty,Empty,inferInstance,inferInstance,fun _ _ => false,by simp,by simp,?_⟩
    exact fun _ _ _ => funext (fun a => nomatch a)
  | succ t ih =>
    obtain ⟨A,B,ia,ib,M,hA,hB,hM⟩ := ih
    refine ⟨A ⊕ A ⊕ B ⊕ Unit, B ⊕ B ⊕ Unit, inferInstance, inferInstance, double M,
      ?_, ?_, detect_double M hM⟩
    · simp only [Fintype.card_sum, Fintype.card_unit, Nat.add_sub_cancel, hA]
      rw [hB]
      cases t with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    simp only [Fintype.card_sum, Fintype.card_unit, pow_succ]
    omega

omit [DecidableEq B] in
def tile (N : ℕ) (M : B → A → Bool) (i : Fin N × B) (j : Fin N × A) :=
  if i.1 = j.1 then M i.2 j.2 else false

omit [DecidableEq B] [Fintype B] in
lemma tile_detect (N : ℕ) (M : B → A → Bool) (h : Detect M) : Detect (tile N M) := by
  have eq (x : Fin N × A → Bool) (i : Fin N) (j : B) :
      readMask (tile N M (i,j)) x = readMask (M j) (fun k => x (i,k)) := by
    unfold readMask
    rw [Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ _)]
    · simp [tile]
    · intro k _ hk; simp [tile, hk.symm]
  intro x y he
  funext ⟨i,k⟩
  exact congrFun (h (fun j => x (i,j)) (fun j => y (i,j)) (fun j => by
    rw [← eq, ← eq, he])) k

omit [DecidableEq B] [Fintype A] in
lemma tile_weight (N : ℕ) (M : B → A → Bool) (j : Fin N × A) :
    (∑ i, if tile N M i j then 1 else 0 : ℕ) ≤ Fintype.card B := by
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem j.1 (mem_univ _)]
  · simp [tile, sum_boole]
    exact card_le_univ _
  · intro k _ hk; simp [tile, hk]

def pad (e : A ↪ B) (x : A → Bool) : B → Bool := Function.extend e x (fun _ => false)

omit [DecidableEq B] [Fintype A] [Fintype B] in
lemma pad_inj (e : A ↪ B) : Function.Injective (pad e) := by
  intro x y h
  funext i
  simpa [pad, e.injective.extend_apply] using congrFun h (e i)

omit [DecidableEq B] in
lemma padded (e : A ↪ B) (m : B → Bool) (x : A → Bool) :
    readMask m (pad e x) = readMask (m ∘ e) x := by
  classical
  unfold readMask
  rw [← sum_subset (subset_univ (univ.image e)) (f := fun i => if m i && pad e x i then (1:ℤ) else 0)
    (by intro i _ hi; simp only [mem_image, mem_univ, true_and] at hi
        simp [pad, Function.extend_apply' _ _ _ hi]),
    sum_image e.injective.injOn]
  simp [pad, e.injective.extend_apply]

end OneMax.Local
