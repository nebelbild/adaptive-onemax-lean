import OneMax.Local.Weigh
noncomputable section
namespace OneMax.Local
open MeasureTheory Finset Filter Real
open scoped ENNReal Classical Topology
variable {n q : ℕ} {δ c : ℝ}

attribute [local instance] Static.fin

lemma as_mass (x z : Bits n) : score x z =
    (n:ℤ) - coinSum (fun _ => true) x - coinSum (fun _ => true) z + 2*coinSum x z := by
  rw [show (n:ℤ) = ∑ _ : Fin n, (1:ℤ) by simp]
  unfold score coinSum
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases hx : x j <;> cases hz : z j <;> norm_num [hx,hz]

def panels (T : Static n) : Fin (T.count+1) → Bits n :=
  Fin.cons (fun _ => true) T.rows

def weighAsk (X : Fin q → Bits n) (h : List ℤ) : Bits n :=
  if hq : h.length < q then X ⟨h.length,hq⟩ else zeroBits n

lemma lengths (X : List ℤ → Bits n) (z : Bits n) (i : ℕ) :
    ((weighTree X).history z i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Tree.history, ih]

lemma first_rows (X : Fin q → Bits n) (z : Bits n) (i : ℕ) (hi : q ≤ i) :
    ((weighTree (weighAsk X)).history z i).take q = List.ofFn fun j => coinSum (X j) z := by
  have base (k : ℕ) (hk : k ≤ q) :
      (weighTree (weighAsk X)).history z k = List.ofFn fun j : Fin k =>
        coinSum (X (j.castLE hk)) z := by
    induction k with
    | zero => simp [Tree.history]
    | succ k ih =>
      have hl : k < q := hk
      rw [Tree.history,ih hl.le,List.ofFn_succ']
      simp [weighTree,weighAsk,hl,List.concat_eq_append,Fin.last]
  induction i,hi using Nat.le_induction with
  | base => rw [base q le_rfl]; simp
  | succ k hk ih =>
    rw [Tree.history,List.take_append_of_le_length (by rw [lengths]; exact hk)]
    exact ih

def trialScale (X : Fin q → Bits n) (d : List ℤ → Bits n) : ScaleRun n where
  x := weighAsk X
  out h := if q ≤ h.length then some (d (h.take q)) else none
  τ _ := q
  discrete _ _ := ⟨q,rfl⟩
  guess z := d (List.ofFn fun j => coinSum (X j) z)
  acts z i := by
    simp only [lengths,Nat.cast_le]
    split_ifs with hi
    · rw [first_rows X z i hi]
    · rfl

lemma scale_exact (T : Static n) (h : 2^n ≤ T.successes.card) :
    ∃ d : List ℤ → Bits n, ∀ z, (trialScale (panels T) d).wins z := by
  have hu := eq_univ_of_card T.successes ((card_le_univ _).antisymm ((bits_card n).le.trans h))
  have ho (z : Bits n) : T.output z = z :=
    (mem_filter.mp (show z ∈ T.successes by simp [hu])).2
  let enc := fun z => List.ofFn fun j => coinSum (panels T j) z
  have inj : Function.Injective enc := by
    intro x y he
    have e := List.ofFn_injective he
    have h₀ : coinSum (fun _ => true) x = coinSum (fun _ => true) y := by
      simpa [panels] using congrFun e 0
    refine (ho x).symm.trans ((output_unique T fun i => ?_).trans (ho y))
    have h₁ : coinSum (T.rows i) x = coinSum (T.rows i) y := by
      simpa [panels] using congrFun e i.succ
    rw [as_mass,as_mass,h₀,h₁]
  exact ⟨Function.invFun enc,fun z => ⟨ENNReal.natCast_ne_top _,Function.leftInverse_invFun inj z⟩⟩

end OneMax.Local
