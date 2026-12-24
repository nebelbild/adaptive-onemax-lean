import OneMax.Local.ScriptWalk
noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n K N : ℕ} (e : Equiv.Perm (Fin n)) (s : ℕ)

/-- Reserve two scores per suspect site, padding unused slots with the sweep origin. -/
theorem extra_indices (K : ℕ) (g : Fin (N+1) → ℤ) :
    ∃ f : Fin (2*(s*K)) → ℕ, (suspect e K g).card ≤ s*K →
      ∀ i ∈ suspect e K g, (∃ j, f j = (e.symm i).val) ∧
        (∃ j, f j = (e.symm i).val+1) := by
  by_cases h : (suspect e K g).card ≤ s*K
  · let U := suspect e K g
    let I := U.image (fun i => (e.symm i).val) ∪ U.image (fun i => (e.symm i).val+1)
    have hi : I.card ≤ 2*(s*K) := by
      apply (card_union_le ..).trans
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h)
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Fin (2*(s*K)))
      (by simpa using hi)
    let f := Function.extend emb (Subtype.val : I → ℕ) (fun _ => 0)
    have hc (a) (ha : a ∈ I) : ∃ j, f j = a :=
      ⟨emb ⟨a,ha⟩,emb.injective.extend_apply (Subtype.val : I → ℕ) (fun _ => 0) ⟨a,ha⟩⟩
    exact ⟨f,fun _ i hi => ⟨hc _ (mem_union_left _ (mem_image_of_mem _ hi)),
      hc _ (mem_union_right _ (mem_image_of_mem _ hi))⟩⟩
  exact ⟨fun _ => 0,fun ha => (h ha).elim⟩

def extra (K : ℕ) (g : Fin (N+1) → ℤ) := (extra_indices e s K g).choose

lemma same_repair (x : Bits n) (g : Fin (N+1) → ℤ) (a b : ℕ → ℤ)
    (h : ∀ i, a (extra e s K g i) = b (extra e s K g i)) :
    refineAt e x K s g a = refineAt e x K s g b := by
  dsimp only [refineAt]
  split_ifs with ht
  · funext i
    by_cases hi : i ∈ suspect e K g
    · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := (extra_indices e s K g).choose_spec ht i hi
      have hh := h j
      have hh' := h k
      unfold extra at hh hh'
      rw [hj] at hh
      rw [hk] at hh'
      rw [hh,hh']
    simp [hi]
  rfl

namespace Plan
variable (P : Plan n) (w : P.Input)
def targets := univ.filter (fun z => P.wins z w)

open Script

theorem record {B : Caps} {q : ℕ} (ok : P.fits B q) :
    Nonempty (Replay (P.targets w) q 1 (B.M n) (B.H n)) := by
  let A : Script (P.targets w) P.j := .fixed (probes (zeroBits n) w.1)
  let e := order w.2.2.1
  let est (z : P.targets w) := guess P.C w.1 (A.data z)
  let Y (z : P.targets w) (i : Fin (P.N+1)) := pref e (est z) (i.val*P.K)
  have stable (x y : P.targets w) (he : A.data x = A.data y) : est x = est y :=
    congrArg (guess P.C w.1) he
  let D := A.add Y (fun x y h => by unfold Y; rw [stable x y h])
  let g (z : P.targets w) := coarse e (est z) P.K P.N z.val
  let Z (z : P.targets w) (i) := pref e (est z) (extra e P.s P.K (g z) i)
  have eq (x y : P.targets w) (h : D.data x = D.data y) : est x = est y ∧ g x = g y :=
    ⟨stable x y (A.split h).1,funext (A.split h).2⟩
  let F := D.add Z (fun x y h => by unfold Z; rw [(eq x y h).1,(eq x y h).2])
  have hx (z : P.targets w) :
      refineAt e (est z) P.K P.s (g z) (fun t => score (pref e (est z) t) z.val) = z.val := by
    have hw : P.wins z.val w := (mem_filter.mp z.property).2
    have he : A.data z = readings z.val (zeroBits n) w.1 := probes_pay ..
    dsimp only [g,est]
    rw [he]
    exact hw.2.2.2
  apply pad_replay _ ok.1
  apply F.records
  · intro x y h
    obtain ⟨hd,hz⟩ := D.split h
    obtain ⟨he,hg⟩ := eq x y hd
    have h₁ := hx x
    rw [he,hg] at h₁
    unfold Z at hz
    rw [he,hg] at hz
    exact Subtype.ext (h₁.symm.trans ((same_repair e P.s (est y) (g y)
      (fun t => score (pref e (est y) t) x.val)
      (fun t => score (pref e (est y) t) y.val) hz).trans (hx y)))
  intro z
  have hw : P.wins z.val w := (mem_filter.mp z.property).2
  have hT : n ≤ P.T := by
    have he : seen w.2.1 = univ := eq_univ_of_forall hw.1
    have hb : (seen w.2.1).card ≤ P.T := card_image_le.trans_eq (by simp)
    simpa [he] using hb
  obtain ⟨k,hk,W,hW,h₁,h₂⟩ := store_probes w.1 (zeroBits n) (est z) e
  obtain ⟨_,hb,hp,hw'⟩ := ok
  unfold calls at hb
  unfold changes at hp hw'
  refine ⟨k,le_min (by omega) (le_min (by omega) (by omega)),W,hW,?_⟩
  exact D.mem (A.mem h₁ (fun i => h₂ _)) (fun i => h₂ _)

end Plan
end OneMax.Local
