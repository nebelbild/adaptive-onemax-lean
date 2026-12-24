# Local search on the Boolean cube

## Proposals and scores

The search starts at the all-zero string with a uniformly random hidden
target. Each proposal flips one bit of the current parent. The archive
retains the starting point and every proposed child, so the search can
score a rejected child later.

[`OneMax/Online/Program.lean`](OneMax/Online/Program.lean) defines four commands.

| Command | Effect |
| --- | --- |
| `offer i` | Archive a new child and replace the pending candidate with it. |
| `pay p` | Reveal the score of an archived point while keeping the pending candidate. |
| `take` | Make the pending child the parent and clear the pending choice. |
| `stop p` | End the search and designate an archived point. |

With `chosen` sites, the controller picks the bit before it sees the next
independent uniform symbol, which it may use as private randomness. With
`uniform` sites, that symbol selects the bit and the controller learns its
position when the proposal arrives.

The four budgets apply on every path. [`OneMax/Local/Caps.lean`](OneMax/Local/Caps.lean)
bounds proposals by $B$, queries by $q$, parent changes by $P$ and losses
by $w$. A loss occurs when the controller accepts a child whose true
score is lower than the parent's, whether or not it queries either score.

The two success criteria differ in the role of `stop`. For *return*, the
controller must name the target at `stop`. For *hit*, generating the target
ends the run immediately. The initial point counts, as does a child at
the moment of its proposal, before the acceptance decision.

## Strategies and success probability

A program branches on site symbols and scores. For $n>0$, the theorem
[`correspondence`](OneMax/Online/Program.lean) characterizes the sets of
target and site sequence pairs on which a legal program can succeed.
The same characterization holds for a controller with arbitrary private
state by [`with_memory`](OneMax/Online/Memory.lean).

A randomized controller draws a private tape independently of the target
and sites. Averaging over the tape, target and sites gives the same set of
attainable success probabilities for controllers and for mixtures of
programs, as shown by [`stateful_rates`](OneMax/Online/Stateful.lean).

Write $V(B,q)$ for the supremum of these probabilities with the other
parameters fixed. The benchmark $V(B,B)$ permits the controller to read
each score immediately. [`OneMax/Online/Value.lean`](OneMax/Online/Value.lean)
defines the least query budget that comes within $\delta$ of this benchmark.

$$
q^* = \min\{q\in\{0,\ldots,B\}: V(B,q)\ge V(B,B)-\delta\}.
$$

## Local bounds

Set $a=\min(n,B/n,P/n,1+w/n)$ and $h=\log_2 a$. Theorem 1 assumes
$B,P\ge n$ for all sufficiently large $n$. Since each proposal can cause
at most one parent change and one loss, a cap of $B$ represents an
unlimited budget for either resource.

| Sites | Proposal budget | Fixed tolerance |
| --- | --- | --- |
| Chosen | $B\ge n$ | $0\le\delta<1$ |
| Independent uniform | $B\ge\lceil32n\ln n\rceil$ | $0<\delta<1$ |

For hit, Theorems 1 and 2 also assume $\log K=o(n)$, where

$$
M=\min(B,P,n+2w),\qquad K=\min(B+1,(M+1)(n+1),2^n).
$$

At most $M$ changes are possible, and each parent has $n$ neighbors.
Thus the archive holds at most $K$ distinct points, including the origin
([`OneMax/Online/Capacity.lean`](OneMax/Online/Capacity.lean)).
The replay in [`OneMax/Online/Converse.lean`](OneMax/Online/Converse.lean)
uses the target's rank in order of first appearance to recover the stopping
time of a hit. Revisits leave the rank unchanged. For return, a single
label suffices for all targets, so the bound applies for arbitrary $K$.

[`OneMax/Online/Results.lean`](OneMax/Online/Results.lean) proves
$q^*=\Theta(n/\log_2(2+a))$. In the regime $a\to\infty$, the ratio
$q^*h/n$ tends to $2$, also for uniform sites at tolerance $\delta=1/n$.
In this regime Theorem 2 gives the following limit for each fixed $0<c<2$.

$$
\lim_{n\to\infty}\frac{1}{n}\log_2 V(B,\lfloor cn/h\rfloor)=-1+c/2.
$$

## How the search uses scores

A query records a score. A disclosure lets the controller use all scores
recorded so far. A controller with unrestricted feedback can obtain both
effects immediately with `pay`.

### Score-independent moves

Suppose that for each private tape the movement tree is the same for all
targets once we remove the queries and the final output choice. Proposition 3
bounds success by $K/2^n$, allowing the return choice to use every score.

In [`OneMax/Online/Blind.lean`](OneMax/Online/Blind.lean), `fixed_moves`
constructs a score-free walk that hits each target on every site sequence
where the original program succeeds. The theorem `no_feedback` uses this
coverage property to count successful targets by their first-visit ranks.

### One disclosure

Both constructions in [`OneMax/Online/OneRead.lean`](OneMax/Online/OneRead.lean)
choose the measurement points before consulting their scores. For
$a\to\infty$ and fixed $c>2$, a budget of $\lfloor cn/h\rfloor$ queries
suffices to match $V(B,B)$ at chosen sites and come within $1/n$ at
uniform sites. For $0<c<2$, the supremum of the success probabilities
guaranteed by these constructions has the exponent in Theorem 2.

With chosen sites, the controller follows a fixed tour through the masks,
decodes their scores and walks to the decoded point
([`OneMax/Online/Chosen.lean`](OneMax/Online/Chosen.lean)).

With uniform sites, the controller first takes a random walk to distinguish
the target from distant alternatives. By tossing all the acceptance coins
for an interval in advance, it can score the last accepted child at birth
or reuse the preceding score if it accepts none
([`endpoint`](OneMax/Online/BirthScores.lean)).

For any fixed site sequence, the interval endpoints have the same joint
distribution as in a walk that replaces the visited bits with fresh random
bits ([`vector_law`](OneMax/Online/BirthScores.lean)). It follows that for
each target, both walks meet the decoding and coverage conditions with
the same probability ([`coin_rate`](OneMax/Online/BirthScores.lean)).

To distinguish nearby alternatives, the controller accepts the first flip
at each site in each of six fresh windows and rejects repeats. It groups
these first visits into blocks. In a window that covers all sites, the
number of distinct sites seen so far tells the controller when to record
each block's final score ([`block_arrival`](OneMax/Online/BirthScores.lean)).
The Lean construction in [`OneMax/Local/PanelRate.lean`](OneMax/Local/PanelRate.lean)
takes blocks of width $\lceil h^2\rceil$ with a possibly shorter last block
and treats distances below $\lceil n/h^8\rceil$ as nearby.

If two candidates differ at exactly one site in a block, they cannot give
the same scores at both ends. Together with the random walk measurements,
this observation yields a unique candidate under the decoder's success
conditions ([`unique`](OneMax/Local/SinglePanel.lean)). In the online
construction [`single_panel`](OneMax/Online/Panel.lean), the controller reads
the scores in one batch, then walks toward the decoded point as the remaining
sites arrive.

### Exact matching

For uniform sites with $n\ge4$, $B,P\ge n$ and $w\ge0$, Proposition 7
gives the minimum query budget for matching $V(B,B)$ exactly
([`exact_queries`](OneMax/Online/Results.lean)). Its corollary gives the
minimum number of disclosures. One sweep attains both minima together.

| Criterion | Worst-case queries | Worst-case disclosures |
| --- | ---: | ---: |
| Return | $n$ | $n-1$ |
| Hit | $n-1$ | $n-2$ |

For the corollary, fix the search's private randomness. In
[`OneMax/Local/Exact.lean`](OneMax/Local/Exact.lean), a `Path` records the
successive parents, the set of points queried and the output for each site
sequence and target. A `Schedule` assigns disclosure times to each such run
([`OneMax/Local/Disclosure.lean`](OneMax/Local/Disclosure.lean)). Time counts
proposals, so disclosures made at the same proposal count as one.

For the lower bound, a disclosure at time $i$ reveals scores for every
point generated by then that the run queries, even if it pays later.
Fix the site sequence and compare two targets before either has been hit.
If they agree on every score disclosed so far, the next parent must be
the same. For return, the disclosed scores must also distinguish any
two targets with different outputs.

With fewer disclosures than the table specifies, each private tape misses
a reachable target on some site sequence. Every such pair has positive
probability, so randomizing over tapes still leaves a gap to $V(B,B)$.

The sweep reads the scores of the origin and the first proposal together
before deciding whether to accept that proposal. It then reads each
remaining queried score on the first visit to the corresponding site.
