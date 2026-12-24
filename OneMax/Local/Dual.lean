import OneMax.Local.Masks

namespace OneMax.Local
namespace Certificate
open Finset

lemma distinct : Function.Injective mask := by
  intro i j h
  by_contra ne
  have he := edges i j ne
  rw [h, same_dist.mpr rfl] at he
  have := positive i
  omega

def pending (i : Idx) (S : Finset Idx) (C : Cut) : ℕ :=
  if inside C i then C.2.2 else if ∃ j ∈ S, inside C j then 2*C.2.2 else 0

lemma cross_le (i j : Idx) (S : Finset Idx) (C : Cut) :
    pending i S C ≤ crossing i j C + pending j (S.erase j) C := by
  by_cases hj : inside C j = true
  · cases hi : inside C i <;> simp [pending, crossing, hj, hi]; split <;> omega
  have e : (∃ a ∈ S, inside C a) ↔ (∃ a ∈ S.erase j, inside C a) := by
    constructor
    · rintro ⟨a,h,h'⟩
      exact ⟨a, mem_erase.mpr ⟨by rintro rfl; contradiction, h⟩, h'⟩
    · rintro ⟨a,h,h'⟩
      exact ⟨a, (mem_erase.mp h).2, h'⟩
  cases hi : inside C i <;> simp [pending, crossing, hj, hi, e]

def due (i : Idx) (S : Finset Idx) : ℕ := u i + 2 * (∑ j ∈ S, u j) + (cuts.map (pending i S)).sum

lemma pay {i j : Idx} {S : Finset Idx} (ha : i ∉ S) (hj : j ∈ S) :
    due i S ≤ dist (mask i) (mask j) + due j (S.erase j) := by
  have he := edges i j (fun eq => ha (eq ▸ hj))
  have aux (L : List Cut) : (L.map (pending i S)).sum ≤
      (L.map (crossing i j)).sum + (L.map (pending j (S.erase j))).sum := by
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := cross_le i j S a
      omega
  have := aux cuts
  unfold due
  have := add_sum_erase S u hj
  omega

lemma settled (i : Idx) : due i ∅ ≤ 19 := by
  simpa [due, pending] using endpoint i

def rest := (univ : Finset Idx).erase 0

lemma start : due 0 rest = 768 ∧ rest.card = 31 := by decide +kernel

def slack (b : Bool) (S : Finset Idx) : ℕ := if b then S.card-1 else 0

lemma lower {x : Bits 80} {T : Finset (Bits 80)} {b : Bool} {l : ℕ} (w : Walk b x l T) :
    ∀ i S, i ∉ S → (∀ j ∈ S, mask j ≠ x) → (∀ j ∈ S, mask j ∈ T) →
    due i S ≤ 19 + dist (mask i) x + l + slack b S := by
  induction w with
  | done x =>
    intro i S _ hx hs
    have : S = ∅ := eq_empty_of_forall_notMem fun j hj => hx j hj (mem_singleton.mp (hs j hj))
    subst S; have := settled i; omega
  | @step x y p l T h move w ih =>
    intro i S hi hx hs
    have obs j hj : mask j = y ∨ mask j ∈ T :=
      mem_insert.mp ((mem_insert.mp (hs j hj)).resolve_left (hx j hj))
    have near : dist (mask i) y ≤ dist (mask i) x + 1 :=
      h ▸ triangle (mask i) x y
    by_cases hy : ∃ j ∈ S, mask j = y
    · obtain ⟨j,hj,rfl⟩ := hy
      have pay' := pay hi hj
      by_cases done : S.erase j = ∅
      · rw [done] at pay'; have := settled j; omega
      have other (a) (ha : a ∈ S.erase j) : mask a ≠ mask j :=
        fun he => (mem_erase.mp ha).1 (distinct he)
      have past (a) (ha : a ∈ S.erase j) : mask a ≠ p := by
        rcases move with rfl|⟨_,rfl⟩
        · exact other a ha
        · exact hx a (mem_erase.mp ha).2
      have rec' := ih j (S.erase j) (notMem_erase _ _) past fun a ha =>
        (obs a (mem_erase.mp ha).2).resolve_left (other a ha)
      have hc := card_erase_add_one hj
      have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr done)
      unfold slack at *
      rcases move with rfl|⟨rfl,rfl⟩
      · rw [same_dist.mpr rfl] at rec'
        split_ifs at * <;> omega
      · rw [symm_dist, h] at rec'
        simp only [if_true] at *
        omega
    · have other (a) (ha : a ∈ S) : mask a ≠ y := fun h' => hy ⟨a,ha,h'⟩
      have prev := ih i S hi (by rcases move with rfl|⟨_,rfl⟩; exact other; exact hx)
        fun a ha => (obs a ha).resolve_left (other a ha)
      rcases move with rfl|⟨_,rfl⟩ <;> omega

end Certificate
end OneMax.Local
