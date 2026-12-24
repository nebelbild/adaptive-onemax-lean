import OneMax.Local.Completion
import OneMax.Local.Trade
noncomputable section
namespace OneMax.Local
open Real Filter
open scoped Topology

variable {r : Rule} {b : ℕ → Caps} {δ c : ℝ}

def games (r : Rule) (b : ℕ → Caps) (pool : ∀ n, Pool n (b n)) : Games r b :=
  fun n => complete r (b n) (pool n)

/-- Query complexity of the games obtained by completing each pool. -/
theorem pool_query_complexity (pool : ∀ n, Pool n (b n)) (S : Setup r b δ) :
    let G := games r b pool
    (∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ᶠ n in atTop,
      d ≤ ((G n).star δ:ℝ)*(log (2+(b n).a n)/log 2)/n ∧
      ((G n).star δ:ℝ)*(log (2+(b n).a n)/log 2)/n ≤ D) ∧
    (Tendsto (fun n => (b n).a n) atTop atTop →
      Tendsto (fun n => ((G n).star δ:ℝ)*(b n).h n/n) atTop (𝓝 2)) :=
  game_query_complexity (games r b pool) S

/-- Success exponent for completed pools below the query threshold. -/
theorem pool_success_exponent (pool : ∀ n, Pool n (b n)) (S : Setup r b δ)
    (ha : Tendsto (fun n => (b n).a n) atTop atTop) (hc : 0 < c) (hc' : c < 2) :
    let V := fun n => (games r b pool n).V ⌊c*n/(b n).h n⌋₊
    (∀ᶠ n in atTop, 0 < V n) ∧
      Tendsto (fun n => log (V n) / log 2 / n) atTop (𝓝 (-1+c/2)) :=
  game_success_exponent (games r b pool) S ha hc hc'

end OneMax.Local
