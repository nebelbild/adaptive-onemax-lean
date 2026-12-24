import OneMax.Online.Panel
import OneMax.Local.PanelRate
import OneMax.Online.Results

noncomputable section
namespace OneMax.Local.Online.Batch
open Real Filter
open scoped Topology
variable {n q : ℕ} {r : Rule} {B : Caps} {b : ℕ → Caps} {δ c ρ : ℝ}

/-- Success guarantees for fixed mask tours and uniform-site panels.
    Both constructions select the measurement points before reading their scores. -/
inductive Certificate (n : ℕ) : Rule → Caps → ℕ → ℝ → Prop
  | idle {r : Rule} {B : Caps} {q : ℕ} : Certificate n r B q 0
  | masks {B : Caps} {q : ℕ} (T : Static n) (ok : T.fits B q) :
    Certificate n .chosen B q ((T.successes.card:ℝ)/2^n)
  | panel {B : Caps} {q : ℕ} (P : Plan n) (ok : Panels.fits P B q) :
    Certificate n .uniform B q (Panels.probability P)

def value (n : ℕ) (r : Rule) (B : Caps) (q : ℕ) := sSup {p | Certificate n r B q p}

lemma realizable {p : ℝ} (hn : 4 ≤ n) (A : Certificate n r B q p) : p ≤ V n r B q := by
  letI : NeZero n := ⟨by omega⟩
  rw [value_eq hn]
  apply Game.achieves
  cases A with
  | idle => exact (game _ _ hn).zero _
  | masks T ok => exact Online.masks T ok
  | panel P ok => exact single_panel P ok

lemma achieved {p : ℝ} (hn : 4 ≤ n) (A : Certificate n r B q p) :
    p ≤ value n r B q := le_csSup (s := {x | Certificate n r B q x})
      ⟨V n r B q,fun _ t => realizable hn t⟩ A

lemma below (hn : 4 ≤ n) : value n r B q ≤ V n r B q :=
  csSup_le (s := {x | Certificate n r B q x}) ⟨0,.idle⟩ (fun _ t => realizable hn t)

def factor (r : Rule) (n : ℕ) : ℝ := 1 - (if r = .chosen then 0 else 1/(n:ℝ))

lemma obtain_panel (S : Setup r b δ) (ha : Tendsto (fun n => (b n).a n) atTop atTop)
    (hp : 0 < ρ) (hc : 2*ρ < c) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, (m:ℝ) ≤ ρ*n → ∃ p, Certificate n r (b n) ((b n).budget c n) p ∧
      (2:ℝ)^m*factor r n/2^n ≤ p := by
  cases r with
  | chosen =>
    obtain ⟨h₀,hu⟩ := Local.chosen hp hc
    filter_upwards [S.legal,(grows_h ha).eventually (eventually_ge_atTop h₀),
      eventually_gt_atTop 0] with n legal large hn
    intro m hm le
    obtain ⟨T,u,v,w,x,y⟩ := hu n (b n) hn legal large m hm le
    refine ⟨_,.masks T ⟨u,v,w,x⟩,?_⟩
    simp only [factor,if_true,sub_zero,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast y) (by positivity)
  | uniform =>
    obtain ⟨h₀,hu⟩ := Panels.supply hp hc
    filter_upwards [S.legal,(S.coin rfl).2,hu,(grows_h ha).eventually
      (eventually_ge_atTop h₀)] with n legal size H large
    intro m hm le
    obtain ⟨P,ok,y⟩ := H (b n) legal size large m hm le
    exact ⟨_,.panel P ok,by simpa [factor] using y⟩

/-- For `c > 2`, one disclosure attains the full-budget benchmark at chosen sites
    and comes within `1/n` at uniform sites. -/
theorem one_read_threshold (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 2 < c) :
    ∀ᶠ n in atTop, ∃ p, Certificate n r (b n) ((b n).budget c n) p ∧
      V n r (b n) (b n).B - (if r = .chosen then 0 else 1/(n:ℝ)) ≤ p := by
  filter_upwards [obtain_panel S ha (ρ := 1) zero_lt_one (by linarith : 2*1<c),
    eventually_ge_atTop 4] with n H hn
  obtain ⟨p,A,t⟩ := H n le_rfl (by simp)
  rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)] at t
  refine ⟨p,A,?_⟩
  rw [value_eq hn]
  apply le_trans (sub_le_sub_right ((game r (b n) hn).bounded _) _)
  exact t

def rateAt (r : Rule) (b : ℕ → Caps) (c : ℝ) (n : ℕ) :=
  log (value n r (b n) ((b n).budget c n)) / log 2 / n

lemma attainable_exponent (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 0 < c) (hc' : c < 2)
    {a : ℝ} (h : a < -1+c/2) :
    ∀ᶠ n in atTop, 0 < value n r (b n) ((b n).budget c n) ∧ a < rateAt r b c n := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show max 0 (1+a) < c/2 by rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hp,hh⟩ := max_lt_iff.mp hρ
  have ht : 2*ρ < c := by linarith
  have hl := (growing.const_div_atTop 2).eventually_lt_const (by linarith : 0 < ρ-(1+a))
  filter_upwards [eventually_ge_atTop 4,obtain_panel S ha hp ht,
    eventually_gt_atTop 0,hl] with n h4 hB hn hsmall
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let m := ⌊ρ*n⌋₊
  have hm : (m:ℝ) ≤ ρ*n := Nat.floor_le (by positivity)
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by nlinarith)
  obtain ⟨p,hp',hbp⟩ := hB m hmn hm
  have fact : 1/2 ≤ factor r n := by
    have : (4:ℝ) ≤ n := by exact_mod_cast h4
    cases r
    · norm_num [factor]
    simp only [factor,if_neg (by decide : Rule.uniform ≠ Rule.chosen)]
    field_simp; linarith
  have hb : (2:ℝ)^m*(1/2)/2^n ≤ value n r (b n) ((b n).budget c n) :=
    le_trans (by gcongr) (hbp.trans (achieved h4 hp'))
  have hz : 0 < (2:ℝ)^m*(1/2)/2^n := by positivity
  refine ⟨hz.trans_le hb,?_⟩
  have hlog := log_le_log hz hb
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_div (by norm_num) (by norm_num), log_one] at hlog
  have hml : ρ*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hn'] at hsmall
  have hy : a*n < (m:ℝ)-1-n := by linarith
  rw [rateAt,lt_div_iff₀ hn',lt_div_iff₀ ln2]
  linarith [mul_lt_mul_of_pos_right hy ln2]

/-- Below the threshold, one disclosure attains the optimal exponent for both criteria. -/
theorem one_read_exponent (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 0 < c) (hc' : c < 2) :
    (∀ᶠ n in atTop, 0 < value n r (b n) ((b n).budget c n)) ∧
    Tendsto (rateAt r b c) atTop (𝓝 (-1+c/2)) := by
  have pos := (attainable_exponent S ha hc hc' (by linarith : -1 < -1+c/2)).mono fun _ h => h.1
  refine ⟨pos,tendsto_order.mpr ⟨fun a h => (attainable_exponent S ha hc hc' h).mono
    fun _ h' => h'.2, ?_⟩⟩
  intro a h
  filter_upwards [pos,(local_exponent S ha hc hc').2.eventually_lt_const h,
    eventually_ge_atTop 4] with n hp ht hn
  apply lt_of_le_of_lt _ ht
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (log_le_log hp (below hn))
    ln2.le) (Nat.cast_nonneg _)

end OneMax.Local.Online.Batch
