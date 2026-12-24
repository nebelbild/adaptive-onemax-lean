import OneMax.Online.Window
import OneMax.Online.Chosen

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

variable [NeZero n] {T : ℕ}

omit [NeZero n] in
lemma room (x u : Bits n) : dist x u ≤ n := by
  unfold dist
  exact (sum_le_card_nsmul _ _ 1 (by intro i _; split <;> decide)).trans_eq (by simp)

lemma arrive (t : Bits n) (hx : x ∈ G) (hb : T ≤ b)
    {g : Sites n T → Bits n → ℝ} (ok : ∀ v z, D z →
      g v z ≤ flag (covers v ∧ t = z)) :
    Reach h D x y G n q b (fun z => avg fun v => g v z) := by
  apply window (a' := 0) t g hx hb (by have := room x t; omega)
  intro v H _ got y'
  have hv : reset (seen v) x t ∈ H := by rw [← exposed_end]; exact got T le_rfl
  refine ⟨fun z _ => covers v ∧ t = z,stop_at _ hv ?_,?_⟩
  · rintro z _ _ ⟨h',e⟩
    rw [settles h',e]
  intro z hz
  rw [avg_eq]
  exact ok v z hz

/-- Both refinement rounds query archived prefixes. Only the second
round sees the coarse answers. -/
lemma fixup (P : Plan n) (t : Bits n) (v : Sites n P.T)
    (hx : x ∈ G) (hb : P.T ≤ b)
    (hq : P.N+1+2*(P.s*P.K) ≤ q)
    (store : ∀ i, pref (order v) t i ∈ G) :
    Reach h D x y G n q b (fun z => avg fun u : Sites n P.T =>
      flag (covers u ∧ refineAt (order v) t P.K P.s (coarse (order v) t P.K P.N z)
        (fun i => score (pref (order v) t i) z) = z)) := by
  let e := order v
  apply Reach.readAll (fun i : Fin (P.N+1) => pref e t (i.val*P.K)) (fun _ => store _) (by omega)
  intro E _ g eg
  apply Reach.readAll (fun i => pref e t (extra e P.s P.K g i)) (fun _ => store _) (by omega)
  intro H sub f ef
  apply arrive (finish e t P.K P.s g f) hx hb
  intro u z hz
  have eq : g = coarse e t P.K P.N z := funext (eg z (sub z hz))
  rw [funext (ef z hz),eq]
  have ee := restore (K := P.K) (s := P.s) e t (coarse e t P.K P.N z)
    (fun i => score (pref e t i) z)
  rw [ee]

lemma repair (P : Plan n) (w : Tape n P.l P.j)
    (hx : x ∈ G) (hb : 3*P.T ≤ b)
    (hq : P.j+(P.N+1)+2*(P.s*P.K) ≤ q)
    (store : ∀ i, probes (zeroBits n) w i ∈ G) :
    Reach h D x y G (3*n) q b
      (fun z => avg fun u : Windows n P.T => flag (P.wins z (w,u))) := by
  apply Reach.readAll _ store (by omega)
  intro E _ f he
  let t := guess P.C w f
  simp_rw [avg_prod (α := Sites n P.T) (β := Sites n P.T × Sites n P.T)]
  apply window (a' := 2*n) t _ hx (by omega) (by have := room x t; omega)
  intro v H _ got y'
  have hv : reset (seen v) x t ∈ H := by rw [← exposed_end]; exact got _ le_rfl
  by_cases c : covers v
  · rw [settles c] at hv ⊢
    simp_rw [avg_prod (α := Sites n P.T) (β := Sites n P.T)]
    let inv := fun i => !(t i)
    apply window (a' := n) inv _ hv (by omega) (by have := room t inv; omega)
    intro u U _ path y''
    have hu : reset (seen u) t inv ∈ U := by rw [← exposed_end]; exact path _ le_rfl
    by_cases c' : covers u
    · have loc (i) : pref (order u) t i ∈ U := by
        obtain ⟨j,hj,e⟩ := actual _ t (order_ok u c') i
        rw [e]
        exact path _ hj
      apply (fixup (h := h) (D := E) (y := y'') (b := b-P.T-P.T) (q := q-P.j)
        P t u hu (by omega) (by omega) loc).down le_rfl le_rfl
      intro z hz
      have e : f = readings z (zeroBits n) w := (funext (he z hz)).trans (probes_pay ..)
      simp [Plan.wins,c,c',repaired,t,e]
    apply Reach.none hu
    simp [Plan.wins,c',flag,avg_eq]
  apply Reach.none hv
  simp [Plan.wins,c,flag,avg_eq]

end OneMax.Local.Online
