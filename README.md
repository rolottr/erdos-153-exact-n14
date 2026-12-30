# Erdős Problem #153 — Exact Global Minimum $S_{\min}(14) = 1014$ ($f(14) = 338/35$), Dual-Verified by Two Independent Branch-and-Bound Provers

## Problem Statement and Status

Following Formal Conjectures (`FormalConjectures/ErdosProblems/153.lean`), for a finite Sidon set $A \subset \mathbb{N}$ of cardinality $|A| = n$ with sumset $A + A = \{s_1 < s_2 < \dots < s_t\}$ ($t = \binom{n+1}{2}$), define

$$S(A) := \sum_{i = 1}^{t - 1} (s_{i + 1} - s_i)^2, \qquad Q(A) := \frac{S(A)}{t}, \qquad f(n) := \min_{|A| = n\text{ Sidon}} Q(A).$$

**Erdős Problem #153 (Erdős–Sárközy–Sós) asks whether $f(n) \to \infty$ as $n \to \infty$ and remains OPEN.** This repository reports a finite exact determination of $S_{\min}(14)$ and $f(14)$, together with independent verification of $2 \le n \le 13$; no claim is made on the open asymptotic question.

## v0.2.0 · Lean reductions and finite checks

**Erdős #153 remains open.** The new results prove divergence for several
families of Sidon sets. They also show exactly what remains to prove for the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/81b9ece3370fcb843744d41c74fa69ae8a125ac4/FormalConjectures/ErdosProblems/153.lean).
The finite search for $n=14$ below is independent of the Lean proofs.

For context, the [problem history](https://erdosproblems.ai/wiki/problems/additive_bases/E0153)
records earlier work by Yu Leon Liu and Rajveer Kapoor on near-extremal
Sidon sets. The criteria here can apply to a subset of the measured set.
See also the [statement audit](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/main/audits/FormalConjectures/ErdosProblems/153/Erdos153-erdos_153.json)
for the uniform interpretation of the infimum.

### What the reduction leaves open

Write $D=\max A-\min A$. In [Upstream.lean](lean/erdos153/Erdos153/Upstream.lean),
`Erdos153.f_eq` reindexes the gaps in the upstream infimum. For every fixed
positive integer $c$, `Erdos153.upstream_reduction` proves both directions of

```lean
Tendsto f atTop atTop ↔ remainingGoal c
```

For each natural threshold $M$, the right side asks for $Q(A)\ge M$ for
every sufficiently large $n$ and every size-$n$ Sidon set satisfying all of
the following, with $q=36c^2M$.

- $4D^2 < M n^4$.
- There is no `APWitness A c q`. This certificate uses a progression in a
  Sidon superset of $A$.
- There is no `MixedWitness A c q`. This certificate uses two subsets
  $B,C\subseteq A$ with a small mixed sumset $B+C+C$.
- There is no `HoleWitness A M`. This certificate sums lower bounds from
  intervals with few missing differences.

The [precise size conditions](lean/erdos153/Erdos153/Partial.lean#L1067-L1089)
matter. For $n\ge2$, `outside_remaining` gives the desired bound whenever
one of those four conditions fails. The uniform bound inside this class is
unproved. The equivalence uses the imported definition of $f$ and does not
rely on a proof of the open conjecture.

### Twenty results in [Partial.lean](lean/erdos153/Erdos153/Partial.lean)

All names below belong to `Erdos153`. In the asymptotic statements, a
comparable subset $B$ has size $k\ge n/c$ for fixed $c>0$.

| Declarations | Result |
| --- | --- |
| `diameter_bound`, `dyadic_bound`, `pair_witness` | $4D^2\le t S(A)$, a sum of contributions from disjoint dyadic intervals, and the calibration $Q(\{0,1\})=2/3$. |
| `translate_bound`, `core_bound`, `tendsto_of_cores` | A bound on translated subsets of a Sidon set yields $Q(A)\ge q/(36c^2)$ given suitable cores at $q$ successive scales. Arbitrarily many such scales give divergence. |
| `progression_bound`, `progression_tendsto` | A comparable subset in an arithmetic progression of bounded positive step and at most $k^2+o(n^2)+1$ sites suffices for divergence. |
| `expansion_bound`, `mixed_bound`, `mixed_tendsto` | Divergence follows when $B,C\subseteq A$, $B$ is comparable, $\lvert C\rvert^2/n\to\infty$ and $\lvert B+C+C\rvert\le k^2+o(n^2)$. |
| `box_cluster`, `box_tendsto` | The mixed criterion follows for a comparable subset in an image of a fixed-rank integer box of volume at most $k^2+o(n^2)$. The offset and generators are nonnegative and may vary. |
| `separated_bound`, `holes_edge`, `holes_cost`, `holes_bound` | Separated shifts bound the number of marks near the minimum. At consecutive widths $L_j=L2^j\le D$, let $H_j$ count differences absent in $[z_j,z_j+2L_j)$ with $z_j\ge2L_j$. Then $Q(A)\ge n^{-2}\sum_j L_j^2/(6(n+H_j))$. |
| `harmonic_bound`, `holes_tendsto` | If $n^2(n+H_j)\le c(q-j)L_j^2$ for $0\le j<q$, the bound reaches $\sum_{i=1}^q 1/(6ci)$. Eventual availability for every $q$ suffices. |
| `reduction` | The reindexed infimum diverges exactly when `remainingGoal c` holds. |

### Two computational barriers

**Barrier I.** A discrete relaxation permits finite cost. On 64 and 128
bins the [verifier](compute/barriers/verify_153_compute.py) normalizes
integer weights approximating $(x(1-x))^{-1/4}$ at bin midpoints. It checks
the autocorrelation and Cauchy–Schwarz gap expression with rational arithmetic.
On 128 bins the maximum correlation is about 1.067144 and the expression is
about 26.2773, strictly below 29. This calculation establishes feasibility in
these finite models. It gives neither an optimal constant nor a Sidon realization.

**Barrier II.** The [five Sidon sets](compute/barriers/witnesses.json) of sizes
60, 80, 100, 120 and 150 illustrate why the diameter matters. Their normalized
cost $\Phi=Q(A)/(D/n^2)^2$ is below 31. At $n=150$, $D=220434$ and
$\Phi\approx30.186$. Small normalized cost can coexist with large $Q(A)$.
If $D$ grows proportionally to $n^3$, the diameter bound alone forces
$Q(A)$ to diverge. These finite examples give no infinite family with bounded
$Q(A)$ and leave the bounded-$D/n^2$ regime open.

[Gate 0](compute/README.md) also checks 154 instances of the translate
inequality and six supporting computation packets. These checks are
independent of the formal proofs.

### Reproduce v0.2.0

From the repository root on Linux, use Bash, Python 3.10 or later (standard
library), a C++17 compiler (`g++`), Git, and [elan](https://github.com/leanprover/elan).

```sh
sha256sum --strict -c SHA256SUMS
./verify_compute.sh
./verify_lean.sh
```

The computation script checks the original dataset and its negative controls,
repeats both searches at $n=10$, and runs all seven packets in temporary
directories. The full $n=14$ searches are separate, with commands below.
The Lean script uses Lean 4.36.0, fetches the Mathlib cache on a fresh checkout,
builds the project, replays both proof modules with `leanchecker`, checks dependency
revisions and audits all 32 public theorem and lemma declarations, including
the 20 above and both declarations in `Upstream.lean`. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.

Author of the v0.2.0 additions — Nicolas Fernando Martini
(<nmartini.dev@gmail.com>). See [LICENSE](LICENSE) for their terms.

## Prior Frontier and Credits

- **itsfinidi** (`itsfinidi/erdos-153-sidon-gaps`, EPAD `zzdge4`) proved diameter–gap tradeoff theorems and computed exact $S_{\min}(n)$ for $2 \le n \le 12$.
- **David Balsa** (`davidbp87-droid/erdos-153-sidon-gaps`, EPAD `mgnd6v`, VERIFIED Dec 23, 2026) independently verified $n = 11, 12$ and pushed the exact frontier to **$n = 13$**: $S_{\min}(13) = 794$, $f(13) = 794/91 \approx 8.7253$.
- Minimum diameters rely on the standard exact Optimal Golomb Ruler table **OEIS A003022** ($\operatorname{OGR}(11) = 72$, $\operatorname{OGR}(12) = 85$, $\operatorname{OGR}(13) = 106$, $\operatorname{OGR}(14) = 127$).

## Main Result (New Exact Frontier: $n = 14$)

We extend the exact determination to **$n = 14$** with two completely independent from-scratch C++17 branch-and-bound provers:

$$S_{\min}(14) = \mathbf{<!-- const:S_min_14 -->1014<!-- /const -->}, \qquad f(14) = \frac{<!-- const:S_min_14 -->1014<!-- /const -->}{105} = \mathbf{\frac{<!-- const:f_14_num -->338<!-- /const -->}{<!-- const:f_14_den -->35<!-- /const -->}} \approx <!-- const:f_14_decimal -->9.657143<!-- /const -->,$$

attained at diameter $D^* = <!-- const:n14_D_star -->129<!-- /const -->$ ($\operatorname{OGR}(14) + 2$) by the Sidon set

$$A_{14} = \{0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129\}.$$

### Exact Diameter Cutoff

For $n = 14$, $|A + A| = t = 105$ so there are $m = 104$ positive gaps summing to $2D$. By discrete convexity of $g \mapsto g^2$, any Sidon $14$-set of diameter $D$ satisfies $S(A) \ge L(104, 2D)$, the balanced split of $2D$ into $104$ integer parts. At $D = <!-- const:n14_D_max -->161<!-- /const --> + 1 = 162$:

$$L(104, 324) = 12 \cdot 4^2 + 92 \cdot 3^2 = <!-- const:n14_cutoff_L_next -->1020<!-- /const --> > <!-- const:S_min_14 -->1014<!-- /const -->.$$

Thus every possible Sidon $14$-set with $S(A) \le 1014$ has diameter $D \in [<!-- const:n14_OGR -->127<!-- /const -->, <!-- const:n14_D_max -->161<!-- /const -->]$ (**<!-- const:n14_diameters_count -->35<!-- /const --> diameters**).

### Complete Exact Sequence ($2 \le n \le <!-- const:n_max_exact -->14<!-- /const -->$)

| $n$ | $S_{\min}(n)$ | $f(n)$ (exact) | $f(n)$ (dec) | $\operatorname{OGR}(n)$ | $D^*$ | $D_{\max}$ | Example Global Minimizer |
|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 2 | 2/3 | 0.6667 | 1 | 1 | 1 | `[0, 1]` |
| 3 | 8 | 4/3 | 1.3333 | 3 | 3 | 3 | `[0, 1, 3]` |
| 4 | 18 | 9/5 | 1.8000 | 6 | 6 | 6 | `[0, 1, 4, 6]` |
| 5 | 42 | 14/5 | 2.8000 | 11 | 11 | 11 | `[0, 1, 4, 9, 11]` |
| 6 | 74 | 74/21 | 3.5238 | 17 | 17 | 19 | `[0, 1, 4, 10, 15, 17]` |
| 7 | 126 | 9/2 | 4.5000 | 25 | 25 | 28 | `[0, 1, 4, 10, 18, 23, 25]` |
| 8 | 198 | 11/2 | 5.5000 | 34 | 35 | 40 | `[0, 2, 5, 16, 22, 23, 31, 35]` |
| 9 | 254 | 254/45 | 5.6444 | 44 | 44 | 51 | `[0, 1, 5, 12, 25, 27, 35, 41, 44]` |
| 10 | 376 | 376/55 | 6.8364 | 55 | 60 | 70 | `[0, 1, 9, 14, 24, 35, 41, 53, 57, 60]` |
| 11 | <!-- const:S_min_11 -->476<!-- /const --> | 238/33 | 7.2121 | 72 | 76 | 86 | `[0, 3, 7, 21, 23, 33, 48, 57, 65, 70, 76]` |
| 12 | <!-- const:S_min_12 -->642<!-- /const --> | 107/13 | 8.2308 | 85 | 96 | 110 | `[0, 2, 6, 11, 27, 42, 50, 64, 76, 83, 93, 96]` |
| 13 | <!-- const:S_min_13 -->794<!-- /const --> | 794/91 | 8.7253 | 106 | 109 | 133 | `[0, 2, 9, 12, 32, 47, 48, 72, 76, 90, 98, 103, 109]` |
| **14** | **<!-- const:S_min_14 -->1014<!-- /const -->** | **<!-- const:f_14_num -->338<!-- /const -->/<!-- const:f_14_den -->35<!-- /const -->** | **<!-- const:f_14_decimal -->9.657143<!-- /const -->** | **<!-- const:n14_OGR -->127<!-- /const -->** | **<!-- const:n14_D_star -->129<!-- /const -->** | **<!-- const:n14_D_max -->161<!-- /const -->** | **`[0, 1, 6, 17, 25, 43, 46, 58, 93, 97, 107, 120, 127, 129]`** |

## Dual Independent Verification

Both provers independently reproduce exact $S_{\min}(11) = 476$, $S_{\min}(12) = 642$, $S_{\min}(13) = 794$, and exhaust all **<!-- const:n14_diameters_count -->35<!-- /const -->** diameters $D \in [127, 161]$ for $n = 14$ with completely independent codebases, data structures, branching orders, and lower-bound relaxations:

1. **Prover A (`src/prover_A.cpp`):** 192-bit register-packed bitset difference/midpoint testing, `lo`-first alternating both-ends branching, incremental locked-sum tracking over $[0, p + d_{\min} - 1]$ and $[D + q - d_{\min} + 1, 2D]$, dynamic unused-difference span pruning, and constrained-endpoint convexity bound $L_{\text{ends}}$. Exhausted $D \in [127, 161]$ in **<!-- const:prover_A_nodes_14 -->10437757137<!-- /const -->** nodes (**<!-- const:prover_A_wall_sec_14 -->1059.91<!-- /const --> s** wall on 2 cores), certifying no Sidon $14$-set achieves $S < 1014$.
2. **Prover B (`src/prover_B.cpp`):** Plain byte-array difference and sumset tables (`uint8_t used_diff[]`, `uint8_t sum_present[]`), opposite `hi`-first branching with mirror symmetry (`lo[1] <= D - hi[1]`), fresh conservative locked-sum scan over $[0, p]$ and $[D + q, 2D]$, and plain balanced convexity bound $L(m, \text{span})$. Starting from `inc = 1015`, Prover B independently rediscovered $S = 1014$ at $D = 129$ and exhausted all 35 diameters in **<!-- const:prover_B_nodes_14 -->11264370584<!-- /const -->** nodes (**<!-- const:prover_B_wall_sec_14 -->2115.45<!-- /const --> s** wall on 2 cores).
3. **Deterministic stdlib verifier (`verify.py`):** Verifies all minimizers $2 \le n \le 14$, exact rational values $f(n)$, exact convexity cutoffs, and full dual-prover per-diameter coverage (`data/exact_n2_14.json` SHA-256: `<!-- const:data_sha256 -->1bc6ff2694cd8166905cea28d51f3563cfe219bd2732588ed1910fa254c89517<!-- /const -->`), with planted-fault negative controls.

## Reproduce

```sh
python3 verify.py
python3 verify.py --self-test
python3 verify.py --planted-fault   # exits 10 with VIOLATION:

g++ -O3 -march=native -pthread -std=c++17 -o prover_A src/prover_A.cpp
g++ -O3 -march=native -pthread -std=c++17 -o prover_B src/prover_B.cpp
./prover_A 13 106 133 795 2    # reproduces S_min(13) = 794 in ~47s
./prover_A 14 127 161 1014 2   # certifies S_min(14) = 1014 in ~18 min
./prover_B 14 127 161 1015 2   # independent rediscovery + certification
```
