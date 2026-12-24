import OneMax.Local.Forced

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

variable {A : Path n B} {P w : ℕ} {v : Tape n B}

lemma single (i : ℕ) (z : Pt) : marks n {i} z =
    (n:ℤ) - 1 - z.card + (if i ∈ z then 2 else 0) := by
  by_cases h : i ∈ z
  · simp [marks,h, singleton_inter_of_mem h]
  simp [marks,h,singleton_inter_of_notMem h]

lemma hard_size (hn : 4 ≤ n) : (hard n).card = 2 := by
  simp [hard,show n-3 ≠ n-1 by omega]

lemma separates (hn : 4 ≤ n) (L : A.Legal hit P w q) (C : A.complete hit)
    (hv : ordered v) (hb : n ≤ B) (hi : i ≤ n-3)
    {z : Pt} (hz : z ⊆ range n) (hl : n-1 ∈ z) (hd : ¬(i ∈ z ↔ i ∈ hard n)) :
    ∃ p ∈ A.paid v (hard n), (p = ∅ ∨ ∃ t ≤ i, p = {t}) ∧
       marks n p (hard n) ≠ marks n p z := by
  by_contra! bad
  have hh : n-1 ∈ hard n := by simp [hard]
  have he := L.decision v (hard n) z i (by omega) (two_in hn) hz
    (no_early L hv (by omega) hb hh) (no_early L hv (by omega) hb hl)
    (fun p hp hp' => bad p hp (points hn L C hv hb hi hp'))
  apply hd
  rw [← forced L C hv hb (show i<n-1 by omega) hz hl,
      ← forced L C hv hb (show i<n-1 by omega) (two_in hn) hh,he]

lemma pay_origin (hn : 4 ≤ n) (L : A.Legal hit P w q) (C : A.complete hit)
    (hv : ordered v) (hb : n ≤ B) : ∅ ∈ A.paid v (hard n) := by
  let z : Pt := {0,n-3,n-2,n-1}
  have hz : z ⊆ range n := by
    intro x hx
    simp [z] at hx
    rw [mem_range]; omega
  have hs : z.card = 4 := by
    simp [z,show 0 ≠ n-3 by omega,show 0 ≠ n-2 by omega,show 0 ≠ n-1 by omega,
      show n-3 ≠ n-2 by omega,show n-3 ≠ n-1 by omega,show n-2 ≠ n-1 by omega]
  have hd : 0 ∉ hard n := by simp [hard]; omega
  obtain ⟨p,hp,h,he⟩ := separates hn L C hv hb (Nat.zero_le _) hz (by simp [z])
    (fun h => hd (h.mp (by simp [z])))
  rcases h with rfl|⟨t,ht,rfl⟩
  · exact hp
  have hm : 0 ∈ z := by simp [z]
  rw [show t = 0 by omega,single,single,if_neg hd,if_pos hm,hs,hard_size hn] at he
  omega

lemma pay_each (hn : 4 ≤ n) (L : A.Legal hit P w q) (C : A.complete hit) (hv : ordered v)
    (hb : n ≤ B) (hi : i ≤ n-3) : {i} ∈ A.paid v (hard n) := by
  let j := if i = n-3 then n-2 else i
  have hj : (i = n-3 ∧ j = n-2) ∨ (i ≠ n-3 ∧ j = i) := by
    unfold j; split <;> simp_all
  let z : Pt := {j,n-1}
  have hz : z ⊆ range n := by
    intro x hx
    simp [z] at hx
    rw [mem_range]; omega
  have hs : z.card = 2 := by simp [z,show j ≠ n-1 by omega]
  have hd : ¬(i ∈ z ↔ i ∈ hard n) := by simp [hard,z]; omega
  obtain ⟨p,hp,h,he⟩ := separates hn L C hv hb hi hz (by simp [z]) hd
  rcases h with rfl|⟨t,ht,rfl⟩
  · simp [marks,hs,hard_size hn] at he
  by_cases hti : t = i
  · exact hti ▸ hp
  have h₁ : t ∉ z := by simp [z]; omega
  have h₂ : t ∉ hard n := by simp [hard]; omega
  rw [single,single,if_neg h₁,if_neg h₂,hs,hard_size hn] at he
  contradiction

def needed (n : ℕ) : Finset Pt := insert ∅ ((range (n-2)).image fun i => {i})

lemma pay_lower (hn : 4 ≤ n) (L : A.Legal hit P w q) (C : A.complete hit)
    (hv : ordered v) (hb : n ≤ B) : needed n ⊆ A.paid v (hard n) := by
  refine insert_subset (pay_origin hn L C hv hb) ?_
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  rw [mem_range] at hi
  exact pay_each hn L C hv hb (by omega)

lemma price (hn : 4 ≤ n) : (needed n).card = n-1 := by
  unfold needed
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (by intro x y; simp),card_range]
  omega

lemma one_more (hn : 4 ≤ n) (L : A.Legal false P w q) (C : A.complete false)
    (hv : ordered v) (hb : n ≤ B) : ¬ A.paid v (hard n) ⊆ needed n := by
  intro h
  let z : Pt := {n-3,n-2}
  have hz : z ⊆ range n := by
    intro x hx
    simp [z] at hx
    rw [mem_range]; omega
  have hs : z.card = 2 := by simp [z,show n-3 ≠ n-2 by omega]
  have e := L.report rfl v (hard n) z (two_in hn) hz (by
    intro p hp _
    rcases mem_insert.mp (h hp) with rfl|hm
    · simp [marks,hs,hard_size hn]
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [mem_range] at hi
    have he : i ∈ hard n ↔ i ∈ z := by simp [hard,z]; omega
    simp only [single,he,hard_size hn,hs])
  have ok (x) (hx : x ⊆ range n) : A.out v x = x := C v x (by rw [covers_all hv hb]; exact hx)
  rw [ok _ hz,ok _ (two_in hn)] at e
  have hm : n-1 ∈ z := e ▸ (show n-1 ∈ hard n by simp [hard])
  simp [z] at hm; omega

def cutoff (hit : Bool) (n : ℕ) := if hit then n-1 else n

theorem necessary (hn : 4 ≤ n) (hb : n ≤ B) (L : A.Legal hit P w q)
    (C : A.complete hit) : cutoff hit n ≤ q := by
  obtain ⟨v,hv⟩ := ordered_exists (by omega : 0<n) B
  have h := pay_lower hn L C hv hb
  apply le_trans _ (L.budget v (hard n))
  cases hit
  · have hh := card_lt_card (ssubset_iff_of_subset h |>.mpr (by
      obtain ⟨p,hp,he⟩ := not_subset.mp (one_more hn L C hv hb)
      exact ⟨p,hp,he⟩))
    rw [price hn] at hh
    simp [cutoff]; omega
  · simpa [price hn,cutoff] using card_le_card h

end OneMax.Local.Zero
