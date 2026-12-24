import OneMax.Local.Prefix

noncomputable section
namespace OneMax.Unbiased
open Paper Local Finset MeasureTheory Filter Real
open scoped Classical ENNReal Topology
variable {n q : ℕ}

/-- Cube isometries act simultaneously on the query and the target. -/
def Frame (n : ℕ) := {e : Equiv.Perm (Bits n) // ∀ x z, score (e x) (e z) = score x z}

instance : Fintype (Frame n) := by unfold Frame; infer_instance
instance : Nonempty (Frame n) := ⟨⟨Equiv.refl _,fun _ _ => rfl⟩⟩

def mask (u : Bits n) : Frame n :=
  let f : Bits n → Bits n := fun x i => xor (x i) (u i)
  have t : Function.Involutive f := by
    intro x; funext i; simp [f]
  ⟨⟨f,f,t,t⟩, by
    intro x z
    apply sum_congr rfl
    intro i _
    change (if f x i = f z i then (1:ℤ) else 0) = _
    cases e : u i <;> simp [f,e]⟩

def permute (σ : Equiv.Perm (Fin n)) : Frame n :=
  ⟨⟨fun x => x ∘ σ,fun x => x ∘ σ.symm,by intro x; ext; simp,by intro x; ext; simp⟩,
    fun x z => Equiv.sum_comp σ (fun i => if x i = z i then (1:ℤ) else 0)⟩

def shift (g : Frame n) : Equiv.Perm (Frame n) where
  toFun e := ⟨e.val.trans g.val,fun x z => (g.property _ _).trans (e.property x z)⟩
  invFun e := ⟨e.val.trans g.val.symm,fun x z => by
    change score (g.val.symm _) (g.val.symm _) = _
    rw [← g.property,Equiv.apply_symm_apply,Equiv.apply_symm_apply,e.property]⟩
  left_inv e := by apply Subtype.ext; ext; simp
  right_inv e := by apply Subtype.ext; ext; simp

abbrev Parents (n : ℕ) (h : List ℤ) := Fin h.length → Bits n

/-- An equivariant probability kernel on ordered tuples of parents. -/
structure Operator (n : ℕ) (h : List ℤ) where
  K : Parents n h → Bits n → ℝ
  positive : ∀ P x, 0 ≤ K P x
  total : ∀ P, ∑ x, K P x = 1
  symmetry : ∀ (g : Frame n) P x, K (g.val ∘ P) (g.val x) = K P x

theorem start (k : Operator n []) (P : Parents n []) (x : Bits n) :
    k.K P x = 1 / 2^n := by
  have e (y : Bits n) : k.K P y = k.K P x := by
    let g := mask (fun i => xor (x i) (y i))
    have eq : g.val x = y := by ext; simp [g,mask]
    have ep : g.val ∘ P = P := funext fun i => Fin.elim0 i
    simpa only [eq,ep] using k.symmetry g P x
  have t := k.total P
  simp only [e,sum_const,card_univ,bits_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at t
  exact (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans t)

attribute [local instance] Algorithm.space Algorithm.prob

def previous (h : List ℤ) (P : Parents n h) (p : Policy n) :=
  ∀ i : Fin h.length, p (h.take i.val) = some (P i)

/-- Factor the joint law to express the kernel condition at zero-mass tuples. -/
def legal (A : Algorithm n) :=
  ∀ h : List ℤ, ∃ k : Operator n h, ∀ P : Parents n h,
    MeasurableSet {w | previous h P (A.policy w)} ∧
    ∀ x, MeasurableSet {w | previous h P (A.policy w) ∧ A.policy w h = some x} ∧
      A.μ.real {w | previous h P (A.policy w) ∧ A.policy w h = some x} =
        A.μ.real {w | previous h P (A.policy w)} * k.K P x

end OneMax.Unbiased
