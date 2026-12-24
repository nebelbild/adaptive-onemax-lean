import OneMax.Local.SixWindows
import OneMax.Local.ScriptWalk

noncomputable section
namespace OneMax.Local.Panels
open Finset Real
open scoped Classical
variable {n : ℕ} (P : Plan n)

def queries := P.j + 6*(P.N+1)
def proposals := P.j*P.l + 7*P.T
def changes := P.j*P.l + 7*n
def fits (B : Caps) (q : ℕ) := queries P ≤ q ∧ proposals P ≤ B.B ∧
  changes P ≤ B.P ∧ changes P ≤ B.w

abbrev Input := Tape n P.l P.j × Draws n P.T 6 × Sites n P.T
def good (z : Bits n) (w : Input P) :=
  z ∈ P.C ∧ ¬bad P.C P.s z w.1 ∧ (∀ i, covers (w.2.1 i)) ∧
    ¬near P.s P.K w.2.1 ∧ covers w.2.2

def rate (z : Bits n) := avg fun w => flag (good P z w)
def probability := avg (rate P)

/-- All locations are determined before seeing any answer. The six initial
points may depend on the site tape. -/
abbrev Index := Fin P.j ⊕ Fin 6 × Fin (P.N+1)
def panel (w : Tape n P.l P.j) (v : Draws n P.T 6) (x : Fin 6 → Bits n) :
    Index P → Bits n
  | .inl i => probes (zeroBits n) w i
  | .inr (i,k) => pref (order (v i)) (x i) (k.val*P.K)

def decode (p : Index P → Bits n) (f : Index P → ℤ) : Bits n :=
  if h : ∃ y ∈ P.C, ∀ i, f i = score (p i) y then h.choose else zeroBits n

theorem unique {z : Bits n} {w : Input P} (h : good P z w)
    (x : Fin 6 → Bits n) (f : Index P → ℤ)
    (eq : ∀ i, f i = score (panel P w.1 w.2.1 x i) z) :
    decode P (panel P w.1 w.2.1 x) f = z := by
  let p := panel P w.1 w.2.1 x
  have hit : ∃ y ∈ P.C, ∀ i, f i = score (p i) y := ⟨z,h.1,eq⟩
  rw [decode,dif_pos hit]
  let y := hit.choose
  have both (i) : score (p i) z = score (p i) y := (eq i).symm.trans (hit.choose_spec.2 i)
  have a : readings z (zeroBits n) w.1 = readings y (zeroBits n) w.1 := by
    rw [← probes_pay,← probes_pay]
    exact funext fun i => both (.inl i)
  have close : dist z y < P.s := lt_of_not_ge fun le =>
    h.2.1 ⟨y,hit.choose_spec.1,le,a⟩
  rw [dist_card] at close
  by_contra ne
  have pos : 0 < (diff z y).card := by
    apply card_pos.mpr
    by_contra hv
    exact ne (funext fun i => Eq.symm (by
      by_contra hn; exact hv ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩))
  refine h.2.2.2.1 ⟨_,mem_range.mpr close,_,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    pos,fun i => ⟨h.2.2.1 i,?_⟩⟩
  exact crowded_of_equal (x := x i) P.hk P.blocks (funext fun k => both (.inr (i,k)))

lemma finite [NeZero n] (hl : P.l ≤ n) (ht : 3*n*log n ≤ (P.T:ℝ))
    (H : Shape n P.K P.N P.s) {p : ℝ} (hp : 0 ≤ p)
    (gap : 16*(n:ℝ) ≤ p^2 * P.s * (P.l+1 : ℝ)) {z : Bits n} (hz : z ∈ P.C) :
    1 - (P.C.card*p^P.j + 7/(n:ℝ)^2 + 1/(4*n)) ≤ rate P z := by
  have ht' := missed ht 6
  norm_num only [Nat.cast_ofNat] at ht'
  have hfar := far (j := P.j) P.C P.s z hl hp gap
  have hnear := narrow (T := P.T) H
  let E := fun w : Input P => 1 - (flag (bad P.C P.s z w.1) +
    flag (¬∀ i, covers (w.2.1 i)) + flag (near P.s P.K w.2.1) + flag (¬ covers w.2.2))
  have h : avg E ≤ rate P z := by
    apply avg_le
    intro w
    have nz := flag_nn (good P z w)
    have a := flag_nn (bad P.C P.s z w.1)
    have b := flag_nn (¬∀ i, covers (w.2.1 i))
    have c := flag_nn (near P.s P.K w.2.1)
    have d := flag_nn (¬covers w.2.2)
    unfold E
    by_cases g : bad P.C P.s z w.1
    · linarith [flag_eq g]
    by_cases v : ∀ i, covers (w.2.1 i)
    · by_cases u : near P.s P.K w.2.1
      · linarith [flag_eq u]
      by_cases t : covers w.2.2
      · linarith [flag_eq (show good P z w from ⟨hz,g,v,u,t⟩)]
      linarith [flag_eq t]
    linarith [flag_eq v]
  apply le_trans _ h
  unfold E
  rw [avg_sub,avg_eq,avg_add,avg_add,avg_add]
  simp only [avg_prod,avg_eq]
  rw [show (7:ℝ)/n^2 = 6/n^2 + 1/n^2 by ring]
  have he := cover_square ht
  linarith

lemma mass {r : ℝ} (hr : ∀ z ∈ P.C, r ≤ rate P z) :
    (P.C.card:ℝ)*r/2^n ≤ probability P := by
  have h : (∑ _ ∈ P.C, r) ≤ ∑ z, rate P z :=
    (sum_le_sum hr).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity))
  rw [sum_const,nsmul_eq_mul] at h
  unfold probability avg
  rw [bits_card,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right h (by positivity)

end OneMax.Local.Panels
