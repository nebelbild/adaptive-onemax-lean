import OneMax.Local.LastTwo

noncomputable section
namespace OneMax.Local.Zero
open Finset
open scoped Classical
variable {n B i j k q : ℕ} {hit : Bool}

open MeasureTheory
variable {P w : ℕ}
def pairs (n B : ℕ) : Finset (Tape n B × Pt) := univ ×ˢ (range n).powerset
def possible (n B : ℕ) := (pairs n B).filter fun p => p.2 ⊆ seenAt p.1 B
def wins (A : Path n B) (hit : Bool) := (pairs n B).filter fun p => A.won hit p.1 p.2

lemma has_pair (hn : 4 ≤ n) (B : ℕ) : 0 < (possible n B).card := by
  obtain ⟨v,_⟩ := ordered_exists (by omega : 0<n) B
  exact card_pos.mpr ⟨(v,∅),by simp [possible,pairs]⟩

lemma count_all {A : Path n B} (L : A.Legal hit P w q) :
    wins A hit ⊆ possible n B := by
  intro p hp
  obtain ⟨hm,hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,L.reachable le_rfl (L.success hs)⟩

lemma all_iff (A : Path n B) (hit : Bool) :
    possible n B ⊆ wins A hit ↔ A.complete hit := by
  constructor
  · intro h v z hz
    have hp : (v,z) ∈ pairs n B :=
      mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (hz.trans (domain v le_rfl))⟩
    exact (mem_filter.mp (h (mem_filter.mpr ⟨hp,hz⟩))).2
  intro h p hp
  obtain ⟨hm,hs⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,h _ _ hs⟩

/-- A distribution over paths for the converse bound. -/
structure Mix (n B P w q : ℕ) (hit : Bool) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  run : Ω → Path n B
  legal : ∀ x, (run x).Legal hit P w q
  meas : Measurable fun x => ((wins (run x) hit).card:ℝ)

attribute [local instance] Mix.space Mix.prob
def value (A : Mix n B P w q hit) :=
  (∫ x, ((wins (A.run x) hit).card:ℝ) ∂A.μ) / (pairs n B).card

/-- Candidate path distributions indexed by the score budget. -/
abbrev PathPool (n B P w : ℕ) (hit : Bool) := ∀ q, Set (Mix n B P w q hit)
def options (E : PathPool n B P w hit) (q : ℕ) : Set ℝ :=
  insert 0 (value '' E q ∪
    {x | cutoff hit n ≤ q ∧ x = (wins (strategy n B hit) hit).card / ((pairs n B).card:ℝ)})
def V (E : PathPool n B P w hit) (q : ℕ) := sSup (options E q)
def bench (n B : ℕ) := ((possible n B).card:ℝ) / (pairs n B).card

lemma mix_bound (A : Mix n B P w q hit) {a : ℕ}
    (h : ∀ x, (wins (A.run x) hit).card ≤ a) :
    value A ≤ (a:ℝ)/(pairs n B).card := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e := fun x => Nat.cast_le (α := ℝ) |>.mpr (h x)
  have int := (integrable_const (μ := A.μ) (a:ℝ)).mono' A.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact e x)
  simpa using integral_mono int (integrable_const (μ := A.μ) (a:ℝ)) e

lemma reaches_bench (hn : 4 ≤ n) (hP : n ≤ P) (E : PathPool n B P w hit)
    (hq : cutoff hit n ≤ q) : V E q = bench n B := by
  have exactW := Subset.antisymm (count_all (feasible (B := B) (w := w) hit hn hP))
    ((all_iff _ hit).mpr (achieves n B hit))
  have h : IsGreatest (options E q) (bench n B) := by
    refine ⟨Set.mem_insert_of_mem _ (Or.inr ⟨hq,by rw [exactW]; rfl⟩),?_⟩
    rintro x (rfl | (⟨A,_,rfl⟩ | ⟨_,rfl⟩))
    · unfold bench; positivity
    · exact mix_bound A fun t => card_le_card (count_all (A.legal t))
    · rw [exactW]; exact le_rfl
  exact h.csSup_eq

lemma below (hn : 4 ≤ n) (hb : n ≤ B) (E : PathPool n B P w hit)
    (hq : q < cutoff hit n) : V E q < bench n B := by
  have hp := has_pair hn B
  have ht : 0 < (pairs n B).card := hp.trans_le (card_le_card (filter_subset ..))
  apply lt_of_le_of_lt (b := (((possible n B).card - 1:ℕ):ℝ) / (pairs n B).card)
  · apply csSup_le ⟨0,Set.mem_insert ..⟩
    rintro x (rfl | (⟨A,_,rfl⟩ | ⟨h,_⟩))
    · positivity
    · apply mix_bound
      intro t
      have ss : wins (A.run t) hit ⊂ possible n B :=
        ⟨count_all (A.legal t), fun e => hq.not_ge (necessary hn hb (A.legal t)
          ((all_iff _ hit).mp e))⟩
      have hh := card_lt_card ss
      omega
    · exact False.elim (hq.not_ge h)
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast Nat.sub_lt hp (by decide)

lemma minimum (hn : 4 ≤ n) (hb : n ≤ B) (hP : n ≤ P) (E : PathPool n B P w hit) :
    IsLeast {q | q ≤ B ∧ V E B ≤ V E q} (cutoff hit n) := by
  have ht : cutoff hit n ≤ B := by unfold cutoff; split <;> omega
  rw [reaches_bench hn hP E ht]
  refine ⟨⟨ht,(reaches_bench hn hP E le_rfl).ge⟩,?_⟩
  intro q hq
  exact le_of_not_gt fun h => (below hn hb E h).not_ge hq.2

/-- Zero tolerance means matching the attainable success probability at the full
budget. -/
theorem zero_tolerance (hn : 4 ≤ n) (hb : n ≤ B) (hP : n ≤ P)
    (R : PathPool n B P w false) (H : PathPool n B P w true) :
    IsLeast {q | q ≤ B ∧ V R B ≤ V R q} n ∧
    IsLeast {q | q ≤ B ∧ V H B ≤ V H q} (n-1) :=
  ⟨minimum hn hb hP R,minimum hn hb hP H⟩

end OneMax.Local.Zero
