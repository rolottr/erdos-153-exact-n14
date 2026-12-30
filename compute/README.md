# Gate 0 for Sidon sumset gaps

Run `./verify_compute.sh` from the repository root. The script runs each
verifier on a temporary copy, compares the regenerated `constants.json`
(including the source digest) with the tracked copy and exercises each
negative control. A line beginning with `VIOLATION` during a self-test
describes a deliberately invalid input. The restored control must pass.

## Barrier I · A rational model

[The verifier](barriers/verify_153_compute.py) uses the midpoints
$x_i=(i+1/2)/M$ for $0\le i<M$. It rounds $10^4(x_i(1-x_i))^{-1/4}$
to the nearest integer by comparing fourth powers, then divides the weights
by their sum to get $p_i$. Define

$$R_k=M\sum_{i=0}^{M-k-1}p_i p_{i+k},\qquad v_m=\sum_{i+j=m}p_i p_j.$$

For $M=64,128$ it checks $R_0=\max_k R_k\le 11/10$ and

$$F_{\rm CS}=4R_0^2 \sum_{m=0}^{2M-2}\frac{1}{M^2 v_m}<29.$$

For 128 bins the rounded values are
$R_0\approx$ <!-- const:BARRIER1_M128_R0 -->1.067144<!-- /const --> and
$F_{\rm CS}\approx$ <!-- const:BARRIER1_M128_FCS -->26.2773<!-- /const -->.
The model uses bin masses. It does not impose a common integer Sidon
realization of the sums and differences.

## Barrier II · Finite examples

For each [witness](barriers/witnesses.json), the verifier enumerates its
unordered sums with repetition and checks distinctness. It then computes
$Q(A)$ and $\Phi=Q(A)n^4/D^2$. The last column is the contribution to
$\Phi$ from gaps with midpoint outside $[0.1D,1.9D]$ after translation
to minimum zero. Displayed costs are rounded.

| Size | Diameter | $\Phi$ | Boundary contribution |
| ---: | ---: | ---: | ---: |
| 60 | <!-- const:U60_D -->8949<!-- /const --> | <!-- const:U60_PHI -->28.881<!-- /const --> | <!-- const:U60_PHI_BND10 -->3.546<!-- /const --> |
| 80 | <!-- const:U80_D -->25007<!-- /const --> | <!-- const:U80_PHI -->28.253<!-- /const --> | <!-- const:U80_PHI_BND10 -->3.407<!-- /const --> |
| 100 | <!-- const:U100_D -->58664<!-- /const --> | <!-- const:U100_PHI -->28.680<!-- /const --> | <!-- const:U100_PHI_BND10 -->3.433<!-- /const --> |
| 120 | <!-- const:U120_D -->85615<!-- /const --> | <!-- const:U120_PHI -->29.731<!-- /const --> | <!-- const:U120_PHI_BND10 -->3.446<!-- /const --> |
| 150 | <!-- const:U150_D -->220434<!-- /const --> | <!-- const:U150_PHI -->30.186<!-- /const --> | <!-- const:U150_PHI_BND10 -->3.532<!-- /const --> |

For size 150, group gaps by midpoint distance from the nearer endpoint in
$[D/2^{j+1},D/2^j)$. The contributions strictly decrease from
<!-- const:U150_SHELL_J0 -->12.512<!-- /const --> at $j=0$ to
<!-- const:U150_SHELL_J7 -->0.172<!-- /const --> at $j=7$.
There are <!-- const:U150_ML_J7 -->8<!-- /const --> marks in $[0,D/128]$.
No asymptotic conclusion follows from this sample.

## Algebraic examples and translation bounds

The same verifier constructs four Singer sets and two Erdős–Turán sets.
For the parameter 101, the full costs $Q(A)$ are
<!-- const:SINGER101_F -->37.146<!-- /const --> and
<!-- const:ET101_F -->295.781<!-- /const --> respectively. Averaging over
only those gaps whose midpoint lies in $[0.3D,1.7D]$ gives
<!-- const:SINGER101_B30_MSG -->18.091<!-- /const --> and
<!-- const:ET101_B30_MSG -->100.954<!-- /const -->.

For $B,E\subseteq A$ and shifts $U$, let $k=|B|$, $m=|E|$, $h=|U|$.
Across all eleven sets, <!-- const:TRANSLATE_TESTS -->154<!-- /const -->
choices of subsets and shifts test the inequality

$$2kmh\le nk^2 + h(|B+U|-k^2+3|E+U|).$$

The largest observed left-to-right ratios for Singer parameter 101 and
the size-150 witness were <!-- const:SINGER101_TRANSLATE_MAX -->0.4306<!-- /const -->
and <!-- const:U150_TRANSLATE_MAX -->0.0694<!-- /const --> respectively.

## Six additional finite checks

| Script | Scope |
| --- | --- |
| [translate](translate/verify.py) | 93,696 translate checks and 102 progression probes meeting the size conditions |
| [expansion](expansion/verify.py) | Binning, integer thresholds and rank-two box images |
| [differences](differences/verify.py) | 18,450 pairs of separated shift sets and dyadic charges |
| [pairs](pairs/verify.py) | Correlations, expected gap cost and edits in a relaxed pair-count model |
| [exact](exact/verify.py) | Exact-lag data through diameter 7 and variance tests through diameter 18 |
| [thinning](thinning/verify.py) | Finite matching and sampling checks on Sidon subsets of $\{0,\ldots,7\}$ |

The final three scripts test finite steps in exploratory arguments. The Lean
reduction uses none of the seven computation packets as premises.
