# Adaptive OneMax in Lean 4

Lean 4 and Mathlib formalization of Yu Amano's
[The Query Complexity of OneMax Under Local Generation and Delayed Scoring](https://doi.org/10.83249/eb9g-ph80)
([alphaXiv](https://www.alphaxiv.org/abs/2612.adaptive-queries-onemax-complexity)).

A OneMax query counts the bits in a string that match a uniformly random
$n$-bit target. Each proposal flips one bit of the current parent. The search
can query any point it has generated, including a child it rejected earlier.

Let $B$, $P$ and $w$ bound the numbers of proposals, parent changes and
changes that lower the score, respectively. Write $a=\min(n,B/n,P/n,1+w/n)$.
As $a\to\infty$, two results describe the cost of returning the target.
They hold when the search chooses the bit to flip and also when each bit
position is drawn independently and uniformly with $B\ge\lceil32n\ln n\rceil$.

- Theorem 1 gives the minimum query budget, $(2+o(1))n/\log_2 a$, for coming
  within any fixed additive tolerance $0<\delta<1$ of the best success
  probability attainable with $B$ queries.
- Theorem 2 shows that with $\lfloor cn/\log_2 a\rfloor$ queries for fixed
  $0<c<2$, the optimal success probability decays exponentially as
  $2^{-(1-c/2)n+o(n)}$.

The search can attain both rates with a single disclosure. It records scores
for selected points as it generates them and reads those scores together
just before its final walk.
[`Local.md`](Local.md) explains how the constructions work, when the bounds
extend to generating the target and how many disclosures exact matching requires.

## Build and check

Run these commands from the project root with Lean 4.24.0 and Lake.
[`lean-toolchain`](lean-toolchain) selects the compiler and
[`lake-manifest.json`](lake-manifest.json) pins the dependencies.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true --run Audit.lean
```

[`Audit.lean`](Audit.lean) checks that `OneMax` imports every proof module
and replays each local logical declaration through the Lean kernel.
It permits only `propext`, `Classical.choice` and `Quot.sound`. The audit
also lists the axioms used by each of the 21 declarations in the table
and nine supporting results linked from [`Local.md`](Local.md).

## Theorems

The table follows the paper's numbering. Add the prefix `OneMax.` to each
declaration name. For example, `#check OneMax.Local.Online.local_complexity`
after `import OneMax` displays the statement of Theorem 1 for fixed tolerance.

| Paper | Result | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Local query complexity at fixed tolerance | [`Local.Online.local_complexity`](OneMax/Online/Results.lean) |
| Theorem 1 | Uniform sites at tolerance $1/n$ | [`Local.Online.vanishing_tolerance`](OneMax/Online/Results.lean) |
| Theorem 2 | Success exponent below the threshold | [`Local.Online.local_exponent`](OneMax/Online/Results.lean) |
| Sections 2, 5–7 | One disclosure for chosen and uniform sites | [`Local.Online.Batch.one_read_threshold`](OneMax/Online/OneRead.lean), [`Local.Online.Batch.one_read_exponent`](OneMax/Online/OneRead.lean) |
| Proposition 3 | Success bound for score-independent moves | [`Local.Online.fixed_moves`](OneMax/Online/Blind.lean), [`Local.Online.no_feedback`](OneMax/Online/Blind.lean) |
| Lemma 4 | Adaptive answer sequences | [`Paper.answer_sequences`](OneMax.lean) |
| Lemma 5 | Variable scales | [`Local.variable_scales`](OneMax/Local/Images.lean) |
| Lemma 6 | Generation order and transcript counts | [`Local.order_of_birth`](OneMax/Local/Images.lean), [`Local.Online.Plays.replay`](OneMax/Online/Converse.lean) |
| Proposition 7 | Minimum queries for exact matching | [`Local.Online.exact_queries`](OneMax/Online/Results.lean) |
| Corollary to Proposition 7 | Minimum disclosures for exact matching | [`Local.Zero.exact_disclosures`](OneMax/Local/Disclosure.lean), [`Local.Zero.insufficient_disclosures`](OneMax/Local/Disclosure.lean) |
| Theorem 8 | Expected queries to the first scored hit | [`Paper.first_scored_hit`](OneMax.lean) |
| Theorem 8 | Unbiased search of unrestricted arity | [`Paper.unbiased_hit`](OneMax.lean) |
| Theorem 8 | Optimal success exponent for a uniform target | [`Paper.first_hit_exponent`](OneMax.lean) |
| Appendix B | Binary coin weighing | [`Local.binary_weighing`](OneMax/Local/Depth.lean), [`Local.identification_exponent`](OneMax/Local/Identify.lean) |
| Corollary 9 | Stopping with error | [`Local.stopping_with_error`](OneMax/Local/ErrorLimit.lean) |
| Proposition 10 | Minimum proposals for 31 prescribed masks in 80 bits | [`Local.Certificate.prescribed_masks`](OneMax/Local/Tour.lean) |

In the local model, a hit occurs when the search generates the target.
Theorem 8 counts queries through the first perfect score.

See [`CITATION.cff`](CITATION.cff) for citation details and [`LICENSE`](LICENSE)
for the terms of the MIT license.
