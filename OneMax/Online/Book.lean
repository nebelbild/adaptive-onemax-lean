import OneMax.Online.Machine

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

variable {m M : ℕ}

/-- Time counts accepted moves. A rejected child stays within one flip of its parent
at birth throughout any delay before scoring. -/
def Filed (G : Finset (Bits n)) (x : Bits n) (m : ℕ) :=
  ∃ p : ℕ → Bits n, p 0 = zeroBits n ∧ p m = x ∧
    (∀ i j, i ≤ j → j ≤ m → dist (p j) (p i) ≤ j-i) ∧
    (∀ u ∈ G, ∃ i ≤ m, dist u (p i) ≤ 1)

lemma Filed.add (F : Filed G x m) (i : Fin n) :
    Filed (insert (propose x i) G) x m := by
  obtain ⟨p,hp,hx,seg,hg⟩ := F
  refine ⟨p,hp,hx,seg,fun u hu => ?_⟩
  rcases mem_insert.mp hu with rfl|hg'
  · exact ⟨m,le_rfl,by rw [hx,propose_one]⟩
  exact hg u hg'

lemma Filed.move (F : Filed G x m) (e : dist y x = 1) :
    Filed G y (m+1) := by
  obtain ⟨p,hp,hx,seg,hg⟩ := F
  let f i := if i ≤ m then p i else y
  refine ⟨f,by simp [f,hp],by simp [f],?_,?_⟩
  · intro i j hij hj
    by_cases h : j ≤ m
    · simpa [f,h,hij.trans h] using seg i j hij h
    by_cases g : i ≤ m
    · simp only [f,if_neg h,if_pos g]
      apply (triangle _ x _).trans
      have hh := seg i m g le_rfl
      rw [hx] at hh
      omega
    simp [f,h,g,self]
  intro u hu
  obtain ⟨i,hi,he⟩ := hg u hu
  exact ⟨i,by omega,by simpa [f,hi] using he⟩

def Stored (M : ℕ) (G : Finset (Bits n)) (X : Fin q → Bits n) :=
  ∃ m ≤ M, ∃ x, Filed (G ∪ univ.image X) x m

lemma Stored.make (F : Filed G x m) (le : m ≤ M) (o : zeroBits n ∈ G) :
    Stored M G (fun _ : Fin q => zeroBits n) := by
  have hs : G ∪ univ.image (fun _ : Fin q => zeroBits n) = G := by
    apply union_eq_left.mpr
    intro i hi
    obtain ⟨_,_,rfl⟩ := mem_image.mp hi
    exact o
  exact ⟨m,le,x,hs.symm ▸ F⟩

lemma Stored.transfer {H : Finset (Bits n)} {X : Fin q → Bits n}
    {k : ℕ} {Y : Fin k → Bits n} (A : Stored M G X)
    (sub : H ∪ univ.image Y ⊆ G ∪ univ.image X) : Stored M H Y := by
  obtain ⟨t,ht,p,f,hf,hp,g,hh⟩ := A
  exact ⟨t,ht,p,f,hf,hp,g,fun u hu => hh u (sub hu)⟩

lemma Stored.archive {X : Fin q → Bits n} (A : Stored M G X) :
    Nonempty (Archive X 1 M) := by
  obtain ⟨t,ht,p,f,hf,_,g,hh⟩ := A
  choose i hi hd using fun j => hh (X j) (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
  refine ⟨⟨i,fun j => f (i j),fun j => (hi j).trans ht,?_,fun j k h' => g _ _ h' (hi k),hd⟩⟩
  intro j
  simpa [hf] using g 0 _ (Nat.zero_le _) (hi j)

structure Book (D : Bits n → Prop) (G : Finset (Bits n)) (h : Bool)
    (b q M : ℕ) where
  label : Bits n → ℕ
  ask : Bits n → Fin q → Bits n
  bound : ∀ z, D z → if h then 0 < label z ∧ label z ≤ b else label z = 0
  saved : ∀ z, D z → Stored M G (ask z)
  prior : ∀ z, D z → ∀ u, D u → label z = label u → ∀ i,
    (∀ j < i, score (ask z j) z = score (ask u j) u) → ask z i = ask u i
  sep : ∀ z, D z → ∀ u, D u → label z = label u →
    (∀ j, score (ask z j) z = score (ask u j) u) → z = u

def Book.prepend (p : Bits n) (hp : p ∈ G)
    (K : ∀ t : ℤ, Book (fun z => D z ∧ score p z = t) G h b q M) :
    Book D G h b (q+1) M where
  label z := (K (score p z)).label z
  ask z := Fin.cons p ((K (score p z)).ask z)
  bound z hz := (K _).bound z ⟨hz,rfl⟩
  saved z hz := by
    apply ((K _).saved z ⟨hz,rfl⟩).transfer
    apply union_subset subset_union_left
    intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero]; exact mem_union_left _ hp
    rw [Fin.cons_succ]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  prior z hz u hu e i := by
    refine Fin.cases ?_ (fun k a => ?_) i
    · simp
    have f : score p z = score p u := by simpa using a 0 (Fin.succ_pos _)
    rw [← f] at a e ⊢
    rw [Fin.cons_succ,Fin.cons_succ]
    apply (K _).prior z ⟨hz,rfl⟩ u ⟨hu,f.symm⟩ e k
    intro j hj
    simpa using a j.succ (Fin.succ_lt_succ_iff.mpr hj)
  sep z hz u hu e a := by
    have f : score p z = score p u := by simpa using a 0
    rw [← f] at a e
    exact (K _).sep z ⟨hz,rfl⟩ u ⟨hu,f.symm⟩ e fun j => by simpa using a j.succ

def Book.birth (F : Filed G x m) (le : m ≤ M) (o : zeroBits n ∈ G)
    (p : Bits n) (K : Book (fun z => D z ∧ (h = false ∨ z ≠ p))
      (insert p G) h b q M) : Book D G h (b+1) q M where
  label z := if h then if z = p then 1 else K.label z + 1 else 0
  ask z := if h = true ∧ z = p then fun _ => zeroBits n else K.ask z
  bound z hz := by
    cases h
    · rfl
    by_cases e : z = p
    · simp [e]
    have hh := K.bound z ⟨hz,.inr e⟩
    simp [e] at hh ⊢
    omega
  saved z hz := by
    split
    · exact Stored.make F le o
    rename_i e
    have l : h = false ∨ z ≠ p := by cases h <;> simp_all
    apply (K.saved z ⟨hz,l⟩).transfer
    exact union_subset_union (subset_insert ..) (Subset.refl _)
  prior z hz u hu e i a := by
    cases h
    · have g := (K.bound z ⟨hz,.inl rfl⟩).trans (K.bound u ⟨hu,.inl rfl⟩).symm
      simp at a ⊢
      exact K.prior z ⟨hz,.inl rfl⟩ u ⟨hu,.inl rfl⟩ g i a
    by_cases ez : z = p <;> by_cases eu : u = p
    · simp [ez,eu]
    · have g := K.bound u ⟨hu,.inr eu⟩
      simp [ez,eu] at g e
      omega
    · have g := K.bound z ⟨hz,.inr ez⟩
      simp [ez,eu] at g e
      omega
    simp [ez,eu] at a e ⊢
    exact K.prior z ⟨hz,.inr ez⟩ u ⟨hu,.inr eu⟩ e i a
  sep z hz u hu e a := by
    cases h
    · have g := (K.bound z ⟨hz,.inl rfl⟩).trans (K.bound u ⟨hu,.inl rfl⟩).symm
      simp at a
      exact K.sep z ⟨hz,.inl rfl⟩ u ⟨hu,.inl rfl⟩ g a
    by_cases ez : z = p <;> by_cases eu : u = p
    · exact ez.trans eu.symm
    · have g := K.bound u ⟨hu,.inr eu⟩
      simp [ez,eu] at g e
      omega
    · have g := K.bound z ⟨hz,.inr ez⟩
      simp [ez,eu] at g e
      omega
    simp [ez,eu] at a e
    exact K.sep z ⟨hz,.inr ez⟩ u ⟨hu,.inr eu⟩ e a

end OneMax.Local.Online
