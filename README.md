# Erdős Problem #153 — Exact Global Minimum $S_{\min}(14) = 1014$ ($f(14) = 338/35$), Dual-Verified by Two Independent Branch-and-Bound Provers

## Problem Statement and Status

Following Formal Conjectures (`FormalConjectures/ErdosProblems/153.lean`), for a finite Sidon set $A \subset \mathbb{N}$ of cardinality $|A| = n$ with sumset $A + A = \{s_1 < s_2 < \dots < s_t\}$ ($t = \binom{n+1}{2}$), define

$$S(A) := \sum_{i = 1}^{t - 1} (s_{i + 1} - s_i)^2, \qquad Q(A) := \frac{S(A)}{t}, \qquad f(n) := \min_{|A| = n\text{ Sidon}} Q(A).$$

**Erdős Problem #153 (Erdős–Sárközy–Sós) asks whether $f(n) \to \infty$ as $n \to \infty$ and remains OPEN.** This repository reports a finite exact determination of $S_{\min}(14)$ and $f(14)$, together with independent verification of $2 \le n \le 13$; no claim is made on the open asymptotic question.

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
