import OneMax.Local.Payoffs

/-! Completing a pool of trials with sweeps, mask walks, and batches. -/

noncomputable section
namespace OneMax.Local
open Finset
open scoped Classical

variable {n q k : ℕ} {B : Caps} {r : Rule}

abbrev Pool (n : ℕ) (B : Caps) := ∀ k, Set (Trial n B k)

/-- A strategy offers a lower bound on its probability of success. -/
inductive Offer (r : Rule) (B : Caps) (pool : Pool n B) : ℕ → ℝ → Prop where
  | idle : Offer r B pool 0 0
  | sweep (hn : 0 < n) (hb : B.allows n) : Offer r B pool n (steady r n B)
  | masks {q} (hr : r = .chosen) (T : Static n) (ok : T.fits B q) :
      Offer r B pool q ((T.successes.card:ℝ)/2^n)
  | batches {q} (hr : r = .uniform) (P : Plan n) (ok : P.fits B q) :
      Offer r B pool q P.payoff
  | other {q} (A : Trial n B q) (h : A ∈ pool q) : Offer r B pool q A.runs.rate

lemma idle_run (B : Caps) (n q : ℕ) : ∃ A : Runs n B q, (0:ℝ) ≤ A.rate := by
  obtain ⟨A,h⟩ := fixed_tape (n := n) (B := B) (q := q) void_record
  exact ⟨A, by rw [h]; positivity⟩

theorem Offer.certify {pool : Pool n B} {p : ℝ} (O : Offer r B pool k p) :
    ∃ A : Runs n B k, p ≤ A.rate := by
  cases O with
  | idle => exact idle_run ..
  | sweep hn hb =>
    obtain ⟨A,h⟩ := fixed_tape (sweep_record hn hb)
    refine ⟨A,?_⟩
    rw [h,card_univ,bits_card,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
    exact (steady_bounds hn r B).2
  | masks hr T ok =>
    obtain ⟨A,h⟩ := fixed_tape (static_record T ok)
    exact ⟨A,h.ge⟩
  | batches hr P ok =>
    by_cases h : Nonempty P.Input
    · obtain ⟨A,ha⟩ := finite_tape (B := B) P.good (fun w => P.ledger w ok)
      refine ⟨A,le_of_eq (Eq.trans ?_ ha.symm)⟩
      simp [Plan.payoff, Plan.good]
    letI : IsEmpty P.Input := not_nonempty_iff.mp h
    have hz : P.payoff = 0 := by simp [Plan.payoff,avg]
    rw [hz]
    exact idle_run ..
  | other A _ => exact ⟨A.runs,le_rfl⟩

def complete (r : Rule) (B : Caps) (pool : Pool n B) : Game n r B where
  feasible q := {p | ∃ k ≤ q, ∃ t, Offer r B pool k t ∧ p ≤ t}
  zero q := ⟨0,Nat.zero_le _,0,.idle,le_rfl⟩
  more _ _ h _ hp := by
    obtain ⟨i,hi,o⟩ := hp
    exact ⟨i,hi.trans h,o⟩
  paths q _ p hp := by
    obtain ⟨i,hi,t,o,hle⟩ := hp
    obtain ⟨A,h⟩ := o.certify
    exact ⟨A.pad hi,hle.trans h⟩
  sweep hn hb := ⟨n,le_rfl,_,.sweep hn hb,(steady_bounds hn r B).1⟩
  masks hr q T ok := ⟨q,le_rfl,_,.masks hr T ok,le_rfl⟩
  batches hr q P ok := ⟨q,le_rfl,_,.batches hr P ok,P.earns⟩


/-- Success rates in the pool at budgets up to `q`, with zero for the idle strategy. -/
def poolRates (pool : Pool n B) (q : ℕ) : Set ℝ :=
  insert 0 {p | ∃ k ≤ q, ∃ A ∈ pool k, p = A.runs.rate}

/-- Completing the pool preserves its value when it covers the offered rates. -/
theorem value_eq_pool_sup (pool : Pool n B)
    (cover : ∀ k ≤ q, ∀ p, Offer r B pool k p → ∃ t ∈ poolRates pool q, p ≤ t) :
    (complete r B pool).V q = sSup (poolRates pool q) := by
  let G := complete r B pool
  have sub : poolRates pool q ⊆ G.feasible q := by
    rintro p (rfl|⟨k,hk,A,hA,rfl⟩)
    · exact G.zero q
    exact ⟨k,hk,_,.other A hA,le_rfl⟩
  have bounded : BddAbove (poolRates pool q) := ⟨1,fun _ hp => G.one q _ (sub hp)⟩
  apply le_antisymm
  · apply csSup_le ⟨_,G.zero q⟩
    rintro p ⟨k,hk,t,h,hle⟩
    obtain ⟨u,hu,le⟩ := cover k hk t h
    exact hle.trans (le.trans (le_csSup bounded hu))
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  exact fun _ hp => G.achieves (sub hp)

end OneMax.Local
