import OneMax.Online.Batches
import OneMax.Online.Sweep
import OneMax.Online.Converse

noncomputable section
namespace OneMax.Local.Online
open Finset
open scoped Classical
variable {n b q a : ℕ} {r : Rule} {h : Bool} {D : Bits n → Prop}
  {x y : Bits n} {G : Finset (Bits n)} {d : Bits n → ℕ} {W : Bits n → Sites n b → Prop}

open OneMax.Local.Zero

variable {B : Caps}

lemma Can.force (A : Can .uniform h D x y G a d q W) (v : Sites n b) :
    Can .chosen h D x y G a d q (fun z (_ : Sites n b) => W z v) := by
  induction A with
  | stop p mem ok => exact .stop _ mem (fun z hz l _ => ok z hz l v)
  | pay p mem _ ih => exact .pay _ mem fun u => ih u v
  | take ne ok _ ih => exact .take ne ok (ih v)
  | @offer b D x y G a d q W i _ ih =>
    apply Can.offer (v 0)
    intro _
    have hv : Fin.cons (v 0) (fun j : Fin b => v j.succ) = v := by
      ext j; refine Fin.cases ?_ (fun t => ?_) j <;> simp
    simpa [site,hv] using ih (v 0) (fun j => v j.succ)

lemma benchmark (hn : 4 ≤ n) (hp : n ≤ B.P) :
    bench n B.B ∈ guarantees n .uniform B (cutoff B.hit n) := by
  refine ⟨_,sweep hn hp,?_⟩
  have e : rate (possibleAt (n := n) (b := B.B) ∅) = bench n B.B := by
    trans count n B.B (fun t => t.2 ⊆ seenAt t.1 B.B)
    · rw [← frequency]
      simp only [rate,possibleAt,empty_union,edge]
    unfold count bench possible
    congr 3
    ext t
    simp
  exact e.ge

lemma base (hn : 4 ≤ n) (hb : B.allows n) :
    baseline r n B ∈ guarantees n r B n := by
  letI : NeZero n := ⟨by omega⟩
  have c : cutoff B.hit n ≤ n := by unfold cutoff; split <;> omega
  have e : Plays .uniform B n (possibleAt (n := n) ∅) :=
    (sweep hn hb.2).weaken le_rfl (fun _ _ => Nat.zero_le _) c (by simp)
  cases r with
  | chosen =>
    obtain ⟨v,hv⟩ := ordered_exists (by omega : 0 < n) B.B
    refine ⟨_,Can.force e v,?_⟩
    have ok (z : Bits n) : possibleAt ∅ z v := by
      rw [possibleAt,empty_union,edge,Zero.covers_all hv hb.1]
      exact mem_powerset.mp ((bitsEquiv n) z).property
    simp [rate,baseline,flag,ok,avg_eq]
  | uniform =>
    refine ⟨_,e,?_⟩
    unfold rate baseline
    rw [avg_swap]
    apply avg_le
    intro v
    by_cases t : covers v
    · have ok (z : Bits n) : possibleAt ∅ z v := by
        intro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact mem_union_right _ (mem_image_of_mem _ (t i))
      simp [t,ok,flag,avg_eq]
    rw [flag_no t]
    exact div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity)

/-- The game realizes sweeps, mask walks and uniform batches through the same four
commands. -/
def game (r : Rule) (B : Caps) (hn : 4 ≤ n) : Game n r B where
  feasible := guarantees n r B
  zero q := by
    refine ⟨fun _ _ => False,.stop _ (mem_singleton_self _) (by simp),?_⟩
    exact div_nonneg (sum_nonneg fun _ _ =>
      div_nonneg (sum_nonneg fun _ _ => flag_nn _) (by positivity)) (by positivity)
  more _ _ le _ e := by
    obtain ⟨w,t,u⟩ := e
    exact ⟨w,Can.weaken t le_rfl (by simp) le (by simp),u⟩
  paths q _ p e := by
    letI : NeZero n := ⟨by omega⟩
    obtain ⟨w,t,u⟩ := e
    obtain ⟨A,f⟩ := finite_tape (B := B) (fun v => univ.filter fun z => w z v) t.replay
    exact ⟨A,by simpa [f,rate] using u⟩
  sweep _ := base hn
  masks := by
    letI : NeZero n := ⟨by omega⟩
    rintro rfl q T ok
    exact Online.masks T ok
  batches := by
    letI : NeZero n := ⟨by omega⟩
    rintro rfl q P ok
    exact Online.batches P ok

end OneMax.Local.Online
