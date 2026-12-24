import OneMax.Local.Blocks

noncomputable section
namespace OneMax.Local.Panels
open Finset
open scoped Classical
variable {n L N T s k : ℕ}

def clump (L : ℕ) (S : Finset (Fin n)) (v : Sites n T) :=
  covers v ∧ crowded L S (order v)

lemma relabel (v : Sites n T) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    clump L (S.image σ) (σ ∘ v) ↔ clump L S v := by
  have cov : covers (σ ∘ v) ↔ covers v := by
    unfold covers seen
    constructor
    · intro h i
      obtain ⟨j,hj,e⟩ := mem_image.mp (h (σ i))
      exact mem_image.mpr ⟨j,hj,σ.injective e⟩
    intro h i
    obtain ⟨j,hj,e⟩ := mem_image.mp (h (σ.symm i))
    exact mem_image.mpr ⟨j,hj,by simp [e]⟩
  unfold clump
  rw [cov]
  apply and_congr_right
  intro h
  have eq : order (σ ∘ v) = (order v).trans σ := by
    apply visits_unique (order_ok _ (cov.mpr h))
    intro a
    obtain ⟨t,ht,cond⟩ := order_ok v h a
    refine ⟨t,ht,fun i => ?_⟩
    simpa [Equiv.eq_symm_apply] using cond (σ.symm i)
  rw [eq]
  unfold crowded
  have f : block ((order v).trans σ) L ∘ σ = block (order v) L := by
    funext i; simp [block]
  rw [image_image,f,card_image_of_injective _ σ.injective]

def prob (T L : ℕ) (S : Finset (Fin n)) := avg fun v : Sites n T => flag (clump L S v)

lemma exchange (S U : Finset (Fin n)) (h : S.card = U.card) :
    prob T L S = prob T L U := by
  let e : ↥S ≃ ↥U := Fintype.equivOfCardEq (by simpa using h)
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have g : S.image σ = U := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact e.extendSubtype_mem _ hj
    rw [card_image_of_injective _ σ.injective,h]
  let f : Sites n T ≃ Sites n T := Equiv.arrowCongr (Equiv.refl _) σ
  rw [← g]
  unfold prob avg
  rw [← f.sum_comp (fun v => flag (clump L (S.image σ) v))]
  congr 1
  apply sum_congr rfl
  intro v _
  exact congrArg flag (propext (relabel v σ S)).symm

lemma block_size (e : Equiv.Perm (Fin n)) (hl : 0 < L) (j : ℕ) :
    (univ.filter fun i => block e L i = j).card ≤ L := by
  let p := fun i : Fin n => (e.symm i).val
  have sub : (univ.filter fun i => block e L i = j).image p ⊆ Ico (j*L) ((j+1)*L) := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := mem_image.mp ht
    rw [mem_Ico,← Nat.le_div_iff_mul_le hl,← Nat.div_lt_iff_lt_mul hl]
    have eq : p i / L = j := (mem_filter.mp h).2
    omega
  have hi : Function.Injective p := fun _ _ a => e.symm.injective (Fin.ext a)
  simpa [card_image_of_injective _ hi,Nat.card_Ico,Nat.succ_mul] using card_le_card sub

def family (n s : ℕ) := powersetCard s (univ : Finset (Fin n))

lemma family_size : (family n s).card = n.choose s := by simp [family]

theorem clump_count (e : Equiv.Perm (Fin n)) (hl : 0 < L) (hN : n ≤ N*L)
    (hk : k ≤ N) (hs : s / 2 = k) :
    ((family n s).filter fun S => crowded L S e).card ≤ N.choose k * (k*L).choose s := by
  let F := powersetCard k (range N)
  let buckets := fun j => univ.filter fun i => block e L i = j
  let points := fun I : Finset ℕ => I.biUnion buckets
  have sub : ((family n s).filter fun S => crowded L S e) ⊆
      F.biUnion (fun I => powersetCard s (points I)) := by
    intro S h
    obtain ⟨mem,le⟩ := mem_filter.mp h
    have size := (mem_powersetCard.mp mem).2
    have within : S.image (block e L) ⊆ range N := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr ((e.symm i).isLt.trans_le hN))
    unfold crowded at le
    obtain ⟨I,sub,inside,card⟩ := exists_subsuperset_card_eq within
      (show (S.image (block e L)).card ≤ k by omega) (by simpa)
    refine mem_biUnion.mpr ⟨I,mem_powersetCard.mpr ⟨inside,card⟩,
      mem_powersetCard.mpr ⟨?_,size⟩⟩
    exact fun i hi => mem_biUnion.mpr ⟨_,sub (mem_image_of_mem _ hi),
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  have cnt : F.card = N.choose k := by simp [F]
  rw [← cnt,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I hI
  simp only [card_powersetCard]
  apply Nat.choose_le_choose s
  apply card_biUnion_le.trans
  have le := sum_le_sum (s := I) (fun j _ => block_size e hl j)
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hI).2] at le
  exact le

theorem average_count [NeZero n] (S : Finset (Fin n)) (h : S.card = s)
    (hl : 0 < L) (hN : n ≤ N*L) (hk : k ≤ N) (hs : s / 2 = k) :
    (n.choose s : ℝ)*prob T L S ≤ (N.choose k : ℝ) * (k*L).choose s := by
  calc
    _ = ∑ U ∈ family n s, avg fun v : Sites n T => flag (clump L U v) := by
      rw [← family_size,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun U hU => exchange S U (h.trans (mem_powersetCard.mp hU).2.symm))
    _ ≤ _ := by
      rw [← avg_sum (family n s) (fun v U => flag (clump L U v))]
      apply avg_bound
      intro v
      simp only [flag,sum_boole]
      have le := (card_le_card (show ((family n s).filter fun U => clump L U v) ⊆
          ((family n s).filter fun U => crowded L U (order v)) from
          (fun _ hu => mem_filter.mpr
            ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.2⟩))).trans
        (clump_count (order v) hl hN hk hs)
      exact_mod_cast le

end OneMax.Local.Panels
