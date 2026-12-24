import OneMax.Online.Machine

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

/-- A single tree guarantees the indicated conditional rates simultaneously
for every compatible target. Unused sites remain random. -/
def Reach (h : Bool) (D : Bits n → Prop) (x y : Bits n) (G : Finset (Bits n))
    (a q b : ℕ) (g : Bits n → ℝ) :=
  ∃ W : Bits n → Sites n b → Prop,
    Can .uniform h D x y G a (fun _ => a) q W ∧
    ∀ z, D z → g z ≤ avg fun v => flag (W z v)

variable {g : Bits n → ℝ} {l : ℕ}
lemma Reach.down (L : Reach h D x y G a q b g) {f : Bits n → ℝ} {a' q' : ℕ}
    (ha : a ≤ a') (hq : q ≤ q') (le : ∀ z, D z → f z ≤ g z) :
    Reach h D x y G a' q' b f := by
  obtain ⟨w,t,p⟩ := L
  exact ⟨w,t.weaken ha (fun _ _ => ha) hq (by simp),fun z hz => (le z hz).trans (p z hz)⟩

lemma Reach.none (hx : x ∈ G) (le : ∀ z, D z → g z ≤ 0) : Reach h D x y G a q b g :=
  ⟨fun _ _ => False, .stop _ hx (by simp), fun z hz =>
    (le z hz).trans (div_nonneg (sum_nonneg (fun _ _ => flag_nn _)) (by positivity))⟩

lemma Reach.read (p : Bits n) (hp : p ∈ G)
    (k : ∀ u : ℤ, Reach h (fun z => D z ∧ score p z = u) x y G a q b g) :
    Reach h D x y G a (q+1) b g := by
  unfold Reach at k
  choose ws t l using k
  refine ⟨fun z => ws (score p z) z, .pay p hp ?_,fun z hz => l _ z ⟨hz,rfl⟩⟩
  intro u
  exact (t u).weaken le_rfl (by simp) le_rfl fun z hz _ => by rw [hz.2]; exact id

lemma Reach.readAll (ps : Fin l → Bits n) (loc : ∀ i, ps i ∈ G) (size : l ≤ q)
    (cont : ∀ E : Bits n → Prop, (∀ z, E z → D z) →
      ∀ f : Fin l → ℤ, (∀ z, E z → ∀ i, f i = score (ps i) z) →
        Reach h E x y G a (q-l) b g) :
    Reach h D x y G a q b g := by
  induction l generalizing D q with
  | zero => simpa using cont D (fun _ t => t) (fun _ => 0) (by simp)
  | succ l ih =>
    cases q with
    | zero => omega
    | succ q =>
      apply Reach.read _ (loc 0)
      intro u
      apply ih (fun i => ps i.succ) (fun i => loc _) (by omega)
      intro E sub f ok
      rw [Nat.succ_sub_succ_eq_sub] at cont
      apply cont E (fun z hz => (sub z hz).1) (Fin.cons u f)
      intro z hz i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (sub z hz).2.symm
      simpa using ok z hz j

lemma Reach.draw [NeZero n] (f : Fin n → Bits n → ℝ)
    (next : ∀ i, Reach h D x (propose x i) (insert (propose x i) G) a q b (f i)) :
    Reach h D x y G a q (b+1) (fun z => avg fun i => f i z) := by
  unfold Reach at next
  choose ws t l using next
  refine ⟨fun z v => ws (v 0) z (fun j => v j.succ), .offer 0 ?_,?_⟩
  · intro j
    simpa [site] using t j
  intro z hz
  rw [avg_cons]
  apply avg_le
  intro i
  simpa using l i z hz

lemma Reach.take (ne : x ≠ y) (k : Reach h D y y G a q b g) :
    Reach h D x y G (a+1) q b g := by
  obtain ⟨w,t,l⟩ := k
  refine ⟨w,.take ne (by intro; unfold cost; split <;> omega) ?_,l⟩
  apply t.weaken le_rfl _ le_rfl (by simp)
  intro z _
  dsimp only
  unfold cost; split <;> omega

end OneMax.Local.Online
