import OneMax.Online.Machine

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

variable {l : ℕ}

lemma stop_at (p : Bits n) (hp : p ∈ G) (ok : ∀ z, D z → ∀ v, W z v → p = z) :
    Can r h D x y G a d q W := by
  apply Can.stop p hp
  intro z hz live' v hw
  have e := ok z hz v hw
  exact ⟨live'.resolve_right (by rwa [← e,not_not]),e⟩

lemma collect {ι : Type} (I : Finset ι) (p : ι → Bits n)
    (loc : ∀ i ∈ I, p i ∈ G) (size : I.card ≤ q)
    (cont : ∀ E : Bits n → Prop, (∀ z, E z → D z) →
      ∀ f : ι → ℤ, (∀ z, E z → ∀ i ∈ I, f i = score (p i) z) →
        Can r h E x y G a d (q-I.card) W) :
    Can r h D x y G a d q W := by
  induction I using Finset.induction_on generalizing D q with
  | empty => simpa using cont D (fun _ t => t) (fun _ => 0) (by simp)
  | @insert j I hj ih =>
    rw [card_insert_of_notMem hj] at size cont
    cases q with
    | zero => omega
    | succ k =>
      apply Can.pay (p j) (loc _ (mem_insert_self ..))
      intro u
      apply ih (fun i hi => loc i (mem_insert_of_mem hi)) (by omega)
      intro E sub f ok
      rw [Nat.succ_sub_succ_eq_sub] at cont
      apply cont E (fun z hz => (sub z hz).1) (Function.update f j u)
      intro z hz i hi
      rcases mem_insert.mp hi with rfl|t
      · rw [Function.update_self]; exact (sub z hz).2.symm
      rw [Function.update_of_ne (show i ≠ j by rintro rfl; contradiction)]
      exact ok _ hz i t

lemma as_flip (he : dist x y = 1) : ∃ i, propose x i = y := by
  rw [dist_card,card_eq_one] at he
  obtain ⟨i,hi⟩ := he
  refine ⟨i,funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    have ne := (mem_filter.mp (show i ∈ diff x y by simp [hi])).2
    simp only [propose, Function.update_self]
    cases a : x i <;> cases b : y i <;> simp_all
  have eq : x j = y j := by
    by_contra t
    exact hj (mem_singleton.mp (hi ▸ (mem_filter.mpr ⟨mem_univ _,t⟩ : j ∈ diff x y)))
  simp [propose,hj,eq]

/-- Emit single-site instructions while retaining the archive for the continuation.
The cost bound charges every acceptance as a potential loss. -/
lemma go (t : Bits n) (hx : x ∈ G) (hb : dist x t ≤ b)
    (ha : dist x t ≤ a) (hd : ∀ z, D z → a ≤ d z)
    {goal : Bits n → Prop}
    (k : ∀ G' : Finset (Bits n), G ⊆ G' → t ∈ G' →
      ∀ b' a' : ℕ, b' + dist x t = b → a' + dist x t = a →
        Can .chosen h D t t G' a' (fun _ => a') q (fun z (_ : Sites n b') => goal z)) :
    Can .chosen h D x x G a d q (fun z (_ : Sites n b) => goal z) := by
  induction b generalizing x G a d with
  | zero =>
    have e := same_dist.mp (Nat.eq_zero_of_le_zero hb)
    subst t
    exact (k G (Subset.refl _) hx 0 a (by simp [self]) (by simp [self])).weaken
      le_rfl hd le_rfl (by simp)
  | succ b ih =>
    by_cases he : dist x t = 0
    · have e := same_dist.mp he
      subst t
      exact (k G (Subset.refl _) hx _ a (by simp [self]) (by simp [self])).weaken
        le_rfl hd le_rfl (by simp)
    obtain ⟨u,hu,step⟩ := closer he
    obtain ⟨i,rfl⟩ := as_flip hu
    cases a with
    | zero => omega
    | succ a =>
      apply Can.offer i
      intro j
      simp only [site, if_true]
      apply Can.take (by intro e; rw [← e,self] at hu; omega)
      · intro z hz _
        have := hd z hz
        unfold cost; split <;> omega
      apply ih (mem_insert_self ..) (by omega) (by omega)
      · intro z hz
        have := hd z hz
        unfold cost; split <;> omega
      intro T sub ht b' a' eb ea
      exact k T ((subset_insert ..).trans sub) ht b' a' (by omega) (by omega)

attribute [local instance] Static.fin

lemma tour (T : Static n) (I : Finset T.I) (h0 : zeroBits n ∈ G)
    (old : ∀ i ∉ I, T.query i ∈ G)
    (hb : 2*(∑ i ∈ I, dist (T.query i) (zeroBits n))+n ≤ b)
    (ha : 2*(∑ i ∈ I, dist (T.query i) (zeroBits n))+n ≤ a)
    (hq : T.count ≤ q) :
    Can .chosen h D (zeroBits n) (zeroBits n) G a (fun _ => a) q
      (fun z (_ : Sites n b) => T.output z = z) := by
  induction I using Finset.induction_on generalizing G b a with
  | empty =>
    simp at old
    simp at hb ha
    cases q with
    | zero => simp [Static.count] at hq
    | succ q =>
      apply Can.pay _ h0
      intro u
      apply collect univ T.query (fun i _ => old i) (by simpa [Static.count] using hq)
      intro E sub f ok
      apply go (T.decode u f) h0
      · rw [symm_dist]; exact (Static.movement _).trans hb
      · rw [symm_dist]; exact (Static.movement _).trans ha
      · exact fun _ _ => le_rfl
      intro G' _ ht b' a' _ _
      apply stop_at _ ht
      intro z hz _ eq
      have e := funext fun i => ok z hz i (mem_univ i)
      rw [e,← (sub z hz).2]
      exact eq
  | @insert i I hi ih =>
    rw [sum_insert hi] at hb ha
    apply go (T.query i) h0 (by rw [symm_dist]; omega) (by rw [symm_dist]; omega)
      (fun _ _ => le_rfl)
    intro U hu ht b' a' eb ea
    rw [symm_dist] at eb ea
    apply go (zeroBits n) ht (by omega) (by omega) (fun _ _ => le_rfl)
    intro V hv hv0 b'' a'' f g
    apply ih hv0 _ (by omega) (by omega)
    intro j hj
    by_cases e : j = i
    · exact e.symm ▸ hv ht
    exact hv (hu (old j (by simp [hj,e])))

theorem masks {B : Caps} [NeZero n] (T : Static n) (ok : T.fits B q) :
    (T.successes.card:ℝ)/2^n ∈ guarantees n .chosen B q := by
  have e := tour (D := fun _ => True) (h := B.hit) T univ
    (mem_singleton_self (zeroBits n)) (by simp) ok.2.1 (le_refl T.moves) ok.1
  refine ⟨fun z _ => T.output z = z,
    e.weaken ok.2.2.1 (fun _ _ => ok.2.2.2) le_rfl (by simp),?_⟩
  simp only [rate,avg_eq]
  have aux (z) : flag (T.output z = z) = if T.output z = z then (1:ℝ) else 0 := by
    by_cases c : T.output z = z <;> simp [flag,c]
  simp only [avg,bits_card,aux,sum_boole,Static.successes,Nat.cast_pow,Nat.cast_ofNat,le_refl]

end OneMax.Local.Online
