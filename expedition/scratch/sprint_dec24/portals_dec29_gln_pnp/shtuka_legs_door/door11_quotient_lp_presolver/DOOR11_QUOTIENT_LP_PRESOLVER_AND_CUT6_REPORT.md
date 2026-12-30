# Door 11 · Exact complementary caps and projected swap tariffs

**All objective comparisons passed. The three bundled LPs had zero eliminations.** The general simplex study matched 27/27 before–after optima and the native network study matched 4/4, including three overlapping inputs. Ten simplex comparisons eliminated variables. The best measured result, 15.78×, used a supplied metric path and verified triangle consequences. The basic pass on that same instance took **0.06×** the baseline speed. These measurements support selective use on structured inputs.

**All nine projected optima have explicit cut realizations.** For \(n=2,\gamma=1\) the value is \(2/5\) and \(d_{11}=4/5\). For \(n=3,4\) the six optima are irrational. A rational number claimed as any one of those six optima would fail certification. The proofs below use rational polynomial identities, rational root isolation and rational LP witnesses enclosing each value.

[Replay receipt](VERIFICATION.txt) · [Proof bundle](CERTIFICATES.json) · [Simplex measurements](BENCHMARK.tsv) · [Network measurements](NATIVE.tsv) · [Open PR snapshot](pr_inventory.json)

## 1. Scope and upstream fit

I inspected the bounded [Round 3B report, sections 2 and 4](../NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md), [C1 and C2 oracle](../neon_bedrock_checks/verify_neon_round3b_bedrock.py), [Door 4 moduli experiment](../door4_extremal_rigidity/DOOR4_EXTREMAL_RIGIDITY_REPORT.md) and [Door 8A tariff analysis](../door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md). Door 8A already gives the algebraic tariff values. This study independently checks them by expanding the dual on original pair coordinates and adds constructive CUT certificates and a discrete mass formula. Replay imports no sibling Door code.

The read-only [checkout](https://github.com/Foundation-0/quotient-lp-bounds/tree/abceb7f1e16f10252a7aec92140790b6b3d96df9) is at `abceb7f1e16f10252a7aec92140790b6b3d96df9`. Its `verify.py` computes a pointwise largest nonnegative consistent potential by reverse shortest paths, then routes demand to goals or caps. `verify_independent.py` checks the exact JSON, edge and cap multipliers, primal feasibility, dual flow, gap and deficit conditions. Regeneration matched the stored bundle, the independent checker passed, and all five upstream unit tests passed. The study under `studies/expedition-farkas-peeling` covers residual quotient peeling, a Doob/Bregman bridge and a Sokoban benchmark. Those additional experiments were inventoried, outside the measured suite. I found no separate Delsarte, timecut, ring-loading or general simplex solver in this checkout.

The staged study can live under `studies/complementary-cap-tariff/`. It reuses both upstream entry points for networks. [The two-phase simplex](exact_lp.py) handles general sparse inequalities, including cuts and aggregate rows. All optimal results are checked directly against both the input LP and its dual. No change to the upstream schema, solver or manifest is required.

### Open pull requests

On 2026-12-29, `gh pr list --repo Foundation-0/quotient-lp-bounds --limit 20` returned 14 open PRs. A second query recorded head IDs and paths in [pr_inventory.json](pr_inventory.json). This inventory checks subjects and changed paths, without assuming that the work has merged or auditing every PR proof.

| PR | Subject | Python changes by path |
|---|---|---|
| [30](https://github.com/Foundation-0/quotient-lp-bounds/pull/30) | One-sided fiber diameter | Fiber dual checker |
| [29](https://github.com/Foundation-0/quotient-lp-bounds/pull/29) | PSD correlation completion | Checker and planted faults |
| [28](https://github.com/Foundation-0/quotient-lp-bounds/pull/28) | Nuclear norm completion | None |
| [27](https://github.com/Foundation-0/quotient-lp-bounds/pull/27) | Reversible Markov mixtures | None |
| [26](https://github.com/Foundation-0/quotient-lp-bounds/pull/26) | Lumping and contraction | None |
| [25](https://github.com/Foundation-0/quotient-lp-bounds/pull/25) | Mixing balanced tables | None |
| [24](https://github.com/Foundation-0/quotient-lp-bounds/pull/24) | Debt counters, total variation, Schur identities | None |
| [23](https://github.com/Foundation-0/quotient-lp-bounds/pull/23) | Deficit controller minimax | None |
| [22](https://github.com/Foundation-0/quotient-lp-bounds/pull/22) | Quotients, masking and cycle repairs | None |
| [21](https://github.com/Foundation-0/quotient-lp-bounds/pull/21) | Kernel potentials | None |
| [20](https://github.com/Foundation-0/quotient-lp-bounds/pull/20) | Bounded Collatz excursions | Excursion isomorphism checker |
| [19](https://github.com/Foundation-0/quotient-lp-bounds/pull/19) | Consecutive guess failures | Excursion checker and tests |
| [18](https://github.com/Foundation-0/quotient-lp-bounds/pull/18) | KMS and cyclic chains | None |
| [17](https://github.com/Foundation-0/quotient-lp-bounds/pull/17) | Ring-loading uncrossing and signed cuts | Ring-loading checker |

I found no matching presolver or projected swap tariff module in these paths. In particular, PR 17 concerns a separate signed-cut problem.

## 2. Which cap eliminations are sound

Let \(b_i=Dw_i\), \(B=\sum_i b_i\), \(x_i=\delta(s_i)\) and \(z=\delta(Z)\). The valid squeeze with subadditivity is

\[
 B\le z\le\sum_i x_i\le\sum_i b_i=B,\qquad x_i\le b_i.
\]

Every nonnegative slack \(b_i-x_i\) is zero. This applies to any certified cover inequality and to a complementary pair. The opposite squeeze with \(x_i\ge b_i,\ z\le B\) requires **\(\sum_i x_i\le z\)**. Subadditivity alone gives the other direction. With unit weights the example \((x_1,x_2,z)=(3/2,1,2)\) obeys all the proposed lower marginals, the upper total, subadditivity and even total equality. Adding \(x_1\le3/2\) and maximizing \(x_1\) gives \(3/2\). An invalid substitution would give 1.

### Certificate and cost

[complementary_cap_presolve.py](complementary_cap_presolve.py) accepts \(\max c^\top x+c_0\) with \(Ax\le b,\ x\ge0\). It indexes the strongest available singleton bounds. For each multi-column row it chooses the minimizing endpoint of each coordinate. If any bound is missing or the exact row minimum differs from its right-hand side, the row gives no proof.

For a matched row \(a^\top x\le r\) and singleton rows \(s_jx_j\le q_j\), the [bundle](CERTIFICATES.json) records row IDs and positive multipliers \(\lambda_j=-a_j/s_j\). Row \(-j-1\) encodes the implicit bound \(-x_j\le0\). The checker requires

\[
 a+\sum_j\lambda_j s_j e_j=0,\qquad r+\sum_j\lambda_j q_j=0 .
\]

Deleting one singleton term and dividing the remainder by its positive multiplier proves the reverse of that bound. This shared certificate proves all coordinates without copying a quadratic list of proofs. Substitution moves \(c_F^\top x_F\) into the constant, adjusts every right-hand side, rejects impossible constant rows and retains a lift map. Projection and lifting preserve feasibility and the value of **every feasible point**. The solver also checks the actual optimum both ways, including negative objective coefficients in the controls.

One scan, proof generation, replay and substitution take expected \(O(V+R+\operatorname{nnz} A)\) dictionary and rational operations. This is linear in explicit input size. Bit cost depends on numerator and denominator lengths. Detection is sufficient and incomplete. It performs no general inference of missing cover inequalities.

The optional ordered-path pass derives upper bounds on all chords by adding triangle and shorter-path inequalities. It derives prefix lower bounds from the endpoint floor and suffix caps. Each extra row is a sum of two earlier rows with both IDs recorded. It uses \(O(k^2)\) additions on the complete \(k\)-point metric, skips a slack path, and supplies the result to the same checker. The time for this pass is included.

### Negative controls

* \(U_{1,2}\) has ranks \(0,1,1,1\). The normalized singleton upper bounds both bind, so any proper convex decomposition fixes both singletons at 1. This extreme, monotone, submodular and XOR-subadditive rank has \(1+1>1\).
* For four bits, \(\min(|S|,4-|S|)\), \(|S\cap\{0,1\}|+(|S\cap\{2,3\}|\bmod2)\), and \(\min(|S|,2)\) have unit singletons and totals \(0,2,2\). All 256 ordered XOR inequalities per model pass. All 14 nontrivial complementary splits per model survive without elimination.
* With \(b_1=b_2=1\), dropping the first or second cap permits \((3/2,1/2,2)\) or its swap. Dropping attainment permits \((1/2,1/2,1)\). Dropping subadditivity permits \((1/2,1/2,2)\).
* Tampered weights, stale right-hand sides, repeated aggregates, missing parents, negative cut weights and a changed tariff dual all fail. The verifier also compares the simplex to exact vertex enumeration on 375 bounded two-variable inputs, including infeasible ones.

## 3. Before and after

Timing uses integer `perf_counter_ns` samples. [door11_benchmarks.py](door11_benchmarks.py) alternates run order and reports the ratio of two medians over five paired trials. The numerator includes solving and checking. The denominator includes presolve, checking, solving, lifting and validating the lifted point. Common input construction is outside the timed region. Ratios above 1 mean a speedup. Timings are machine-specific observations, excluded from deterministic proof output.

### Native solver

Both sides call the repository's own synthesizer and independent checker. The three bundled instances have positive arc costs and a feasible zero potential, so no positive coordinate can be forced throughout their feasible sets. The last row reproduces the separate upstream `test_05` chain. Its first zero-cost arc and grounded goal fix two zeros by the generic rule. This is a degenerate bound match, with no positive complementary mass. One pass stops there.

| Native input | Variables | Rows | Optimum both | Shift | Full ns | With pass ns | Speed |
|---|---:|---:|---:|---:|---:|---:|---:|
| `soko_iii14_transmutation_repair` | 40→40 | 152→152 | 155 | 0 | 1523970 | 2742698 | 0.56× |
| `hardin_strip_w4_antidiag_edit_bound` | 48→48 | 257→257 | 717/2 | 0 | 2769819 | 4485285 | 0.62× |
| `multi_agent_cyclic_switch_partition` | 32→32 | 142→142 | 80 | 0 | 1526869 | 2541729 | 0.60× |
| `deep_zero_weight_chain_2000` | 2000→1998 | 2000→1998 | 0 | 0 | 34232492 | 73726741 | 0.46× |

### General sparse simplex

Variables are nonnegative. Row counts include supplied edge rows, even self-loops, plus singleton caps and one upper zero per goal. The orthant is implicit. The path variant is a second run on the same original LP. Reported sizes compare original to final, excluding temporary proof rows. The two tight path variants derive 24 and 126 rows respectively. The 27 runs cover 23 distinct input models.

| Input | Variables | Rows | Blocks | Optimum both | Shift | Full ns | With pass ns | Speed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `soko_iii14_transmutation_repair` | 40→40 | 152→152 | 0 | 155 | 0 | 17597035 | 18723996 | 0.94× |
| `hardin_strip_w4_antidiag_edit_bound` | 48→48 | 257→257 | 0 | 717/2 | 0 | 12293176 | 13810872 | 0.89× |
| `multi_agent_cyclic_switch_partition` | 32→32 | 142→142 | 0 | 80 | 0 | 14782048 | 15755825 | 0.94× |
| `legs-r2-m2` | 6→6 | 7→7 | 0 | 5 | 0 | 239468 | 307253 | 0.78× |
| `legs-r2-m12` | 91→91 | 157→157 | 0 | 30 | 0 | 66422282 | 67194267 | 0.99× |
| `legs-r3-m8` | 72→72 | 141→141 | 0 | 43/2 | 0 | 49206322 | 50099224 | 0.98× |
| `legs-r4-m8` | 91→91 | 191→191 | 0 | 22 | 0 | 84385179 | 83896146 | 1.01× |
| `legs-r2-m2-face` | 9→2 | 17→4 | 4 | 5 | 0 | 1048698 | 345686 | 3.03× |
| `legs-r3-m8-face` | 87→56 | 187→126 | 16 | 43/2 | 0 | 92246562 | 37315249 | 2.47× |
| `quota-8-tight` | 17→8 | 18→8 | 1 | 37 | 0 | 775020 | 503341 | 1.54× |
| `quota-64-tight` | 129→64 | 130→64 | 1 | 317 | 0 | 10754755 | 5385146 | 2.00× |
| `quota-128-tight` | 257→128 | 258→128 | 1 | 635 | 0 | 33660080 | 15021004 | 2.24× |
| `metric-6-tight` | 15→9 | 67→60 | 1 | 7 | 0 | 5714909 | 10740367 | 0.53× |
| `metric-6-tight-path` | 15→0 | 67→0 | 17 | 7 | 0 | 5681411 | 1661398 | 3.42× |
| `metric-12-tight` | 66→54 | 673→660 | 1 | 26 | 0 | 230223919 | 4116249916 | 0.06× |
| `metric-12-tight-path` | 66→0 | 673→0 | 74 | 26 | 0 | 235869192 | 14947343 | 15.78× |
| `CUT6-pack-tight` | 5→0 | 21→0 | 1 | 44/5 | 0 | 799039 | 364858 | 2.19× |
| `legs-r2-m2-slab` | 9→9 | 17→17 | 0 | 5 | 0 | 1047061 | 1183918 | 0.88× |
| `legs-r3-m8-slab` | 87→87 | 187→187 | 0 | 43/2 | 0 | 95833130 | 97572873 | 0.98× |
| `quota-8-loose` | 17→17 | 18→18 | 0 | 37 | 0 | 800511 | 994302 | 0.81× |
| `quota-64-loose` | 129→129 | 130→130 | 0 | 317 | 0 | 11456364 | 12797383 | 0.90× |
| `quota-128-loose` | 257→257 | 258→258 | 0 | 635 | 0 | 35839973 | 38664079 | 0.93× |
| `metric-6-loose` | 15→15 | 67→67 | 0 | 7 | 0 | 6189781 | 6740364 | 0.92× |
| `metric-6-loose-path` | 15→15 | 67→67 | 0 | 7 | 0 | 6245399 | 6828083 | 0.91× |
| `metric-12-loose` | 66→66 | 673→673 | 0 | 26 | 0 | 247065835 | 257780771 | 0.96× |
| `metric-12-loose-path` | 66→66 | 673→673 | 0 | 26 | 0 | 249638671 | 252230103 | 0.99× |
| `CUT6-pack-loose` | 5→5 | 21→21 | 0 | 44/5 | 0 | 781513 | 1011409 | 0.77× |

The moduli generator uses sorted depth profiles of rank \(r\), \(m\) unit additions followed by \(m\) unit removals and cost \(1+(\max b'-\min b')/2\). The four underlying graphs have respectively 6/6, 91/156, 72/140 and 91/190 vertices/arcs. A balanced profile minimizes the spread at each layer. The code verifies that these minima form a path. On the four-leg graph the two middle profiles are \((1,1)\) and \((0,2)\). The balanced path costs \(3/2+1+3/2+1=5\), compared with 6 through \((0,2)\). The certificate has four unit arc multipliers and rejects a \(1/7\) increase to the first interior potential.

* **Face and slab** runs augment the graph with prefix budgets \(p_i\) on a known shortest path, prefix and suffix caps, and \(h_s\le p_i+h_i\). They use a source floor equal to the path value or \(1/7\) below it. These are deliberately constructed optimal-face and near-optimal-face tests. They assume a known bound and provide no evidence of faster shortest-path discovery.
* **Quota** runs use \(k\) capped state prices with caps cycling through \(1/3,\ldots,7/3\), a total bounded above by their sum, and \(k\) predecessor prices each at most one above its state price. All prices enter the objective. A total floor at the cap sum forces \(k+1\) coordinates.
* **Metric** runs use all triangle inequalities, path edge caps \(1/(k-1)\), a long-edge floor and an explicit path inequality. In the tight 12-point case basic substitution increases negative right-hand sides from 1 to 98. This adds phase-I work. The path pass instead fixes all chords before simplex. Its advantage requires the ordered path.
* **CUT6 packing** maximizes total pair coverage by the five specified cuts, with per-cut and per-pair budgets and a floor on \(A_0B_2\). Every cut separates this pair. In every loose family only the floor is reduced by \(1/7\).

## 4. Projected swap tariffs

Let \(C_{ij}=d(A_i,B_j)\), \(A_{ik}=d(A_i,A_k)\), \(B_{jl}=d(B_j,B_l)\). The \(2(n+1)\) points form a pseudometric. The projection has

\[
 C_{0n}+C_{n0}\ge1+\gamma,\quad C_{00}+C_{nn}\le1,\quad
 A_{0i}+A_{in}+B_{0j}+B_{jn}\le1,\quad
 A_{i,i+1},B_{j,j+1}\le1/n .
\]

Put \(M_{ij}=C_{i,j+1}+C_{i+1,j}-C_{ij}-C_{i+1,j+1}\) and \(H_{ij}=\min(C_{ij},C_{i+1,j+1})\). The verifier checks \(\gamma/2\le C_{ij}\le1\), every ordered triangle and both local comparison budgets with \(\rho=6/(\gamma n)\), including \(A_{i,i+1}+|C_{ij}-C_{i+1,j+1}|\le\rho H_{ij}\). The optimum minimizes \(\max M_{ij}/H_{ij}\). At fixed \(t\ge0\) this is linear feasibility using \(M_{ij}\le tC_{ij},tC_{i+1,j+1}\) as two separate rows. Jointly varying \(t\) and prices introduces products. The telescope \(\sum M\ge\gamma>0\) forces a positive optimum.

### Exact values and witnesses

Write \(r(P)\) for the unique zero of \(P(t)\) on \([0,1/2]\) and \(R=n^2t^*/\gamma\). Each row gives **the same optimum in MET and CUT**. The cut count is a witness size. The dual count is the number of nonzero original-row multipliers. The last column uses an integer floor for direct comparison with Door 8A.

| \(n\) | \(\gamma\) | \(t^*_{\rm MET}=t^*_{\rm CUT}\) | Cuts | Dual | Pentagonal violations | \(\lfloor10^7R\rfloor\) |
|---:|---:|---|---:|---:|---:|---:|
| 2 | 1/2 | \(1/5\) | 7 | 13 | 0/60 | 16000000 |
| 2 | 3/4 | \(3/10\) | 7 | 13 | 0/60 | 16000000 |
| 2 | 1 | \(2/5\) | 5 | 13 | 0/60 | 16000000 |
| 3 | 1/2 | \(r(7t^2+12t-1)\) | 12 | 24 | 0/560 | 14334133 |
| 3 | 3/4 | \(r(14t^2+23t-3)\) | 12 | 24 | 0/560 | 14574675 |
| 3 | 1 | \(r(7t^2+11t-2)=(\sqrt{177}-11)/14\) | 10 | 24 | 0/560 | 14812294 |
| 4 | 1/2 | \(r(-11t^3+31t^2+46t-2)\) | 19 | 37 | 0/2520 | 13533130 |
| 4 | 3/4 | \(r(-22t^3+63t^2+88t-6)\) | 19 | 37 | 0/2520 | 13910850 |
| 4 | 1 | \(r(-11t^3+32t^2+42t-4)\) | 17 | 37 | 0/2520 | 14294910 |

[cut6_tariff_cert.py](cut6_tariff_cert.py) verifies opposite endpoint signs and a positive derivative on the entire interval, then excludes every rational-root candidate there for degrees two and three. It bisects 80 times with fractions. Polynomial equalities are verified by reduction modulo the root equation, and every nonzero sign used must be unambiguous by rational interval bounds. For each irrational case a strictly infeasible lower trial and a rational feasible upper trial differ by less than \(10^{-20}\). Their multipliers and cut weights can be evaluated using fractions alone.

### The six-point certificate

Writing \(\delta_S\) for a bipartition semimetric, the primal is

\[
 \tfrac12\delta_{\{B_0,B_1,B_2\}}
 +\tfrac1{10}\delta_{\{A_2,B_2\}}
 +\tfrac3{20}\delta_{\{A_1,A_2,B_2\}}
 +\tfrac3{20}\delta_{\{A_2,B_1,B_2\}}
 +\tfrac1{10}\delta_{\{A_1,A_2,B_1,B_2\}}.
\]

The two within-row chains have steps \(1/4\) and span \(1/2\). The cross table and curvature table are

\[
 C=\begin{pmatrix}1/2&3/4&1\\3/4&4/5&3/4\\1&3/4&1/2\end{pmatrix},
 \qquad M=\begin{pmatrix}1/5&3/10\\3/10&1/5\end{pmatrix}.
\]

Every cell satisfies \(M=(2/5)H\). For any feasible metric use \(H_{00}\le C_{00}\), \(H_{11}\le C_{22}\), bound \(H_{01}\) by the average of \(C_{00}+B_{01}\) and \(A_{12}+C_{22}\), and use the row-swapped bounds on \(H_{10}\). This proves \(\sum H\le2(C_{00}+C_{22})+(A_{01}+A_{12}+B_{01}+B_{12})/2\le5/2\). Hence \(1\le t\sum H\le5t/2\). The checker gets the identity \(5t/2-1\) by combining 13 raw slacks. The metric has tight triangles and lies on the boundary of the cone. The witness establishes membership without a strict-interior claim.

### How the general certificates work

Generation chooses one diagonal per cell, upper left for \(i+j<n\), lower right otherwise. The mean over row exchange and simultaneous reversal gives a symmetric cross table. With \(G=\sum M\), row prefix \(S_i=\sum_{p<i,q} M_{pq}\) and rectangular prefix \(P_{ij}=\sum_{p<i,q<j}M_{pq}\) in that mean, a valid majorant is

\[
 C_{ij}\le\tfrac12+f_i+f_j-P_{ij},\qquad
 f_0=0,\quad f_n=G/2,\quad f_i=(1-G)/4+S_i/2\ (0<i<n).
\]

Indeed \(C_{i0}-C_{in}=S_i-G/2\), while the two endpoint triangles and broken-path budget give \(C_{i0}+C_{in}\le2C_{00}+1/2\). Telescoping the rectangle gives the displayed bound. Write the selected bounds as \(b+LM\) on the full \(n^2\) cell coordinates. A finite series recurrence supplies candidate polynomial numerators for \(t(I-tL)^{-1}b\) and \((I-tL^\top)^{-1}\mathbf1\), using denominators \(1,1+t,1+2t-t^2/2\), respectively. Correctness does not require assuming the selected diagonal is optimal.

**Dual replay** expands the multipliers directly against `h1`, `h2`, `h3`, individual triangles and the two original cell inequalities, with no symmetry restriction on the tested variables. Every pair coefficient cancels identically as a polynomial. The constant equals the stored `dual_sum`. It vanishes at the root with positive multipliers. Any feasible smaller tariff would make the cell slacks strictly positive at this root because \(C_{ij}\ge\gamma/2>0\). This contradicts the zero sum. At the rational lower trial the sum is strictly negative in the six irrational cases.

**Primal replay** constructs cuts from the positive cell masses at the root. Use the entire B row at weight \(1/2\), then one joint suffix \(\{A_i:i>p\}\cup\{B_j:j>q\}\) of weight \(M_{pq}/2\) per cell. Add each row's interior set separately at weight \((1-\gamma)/4\) when positive. Crossing a suffix contributes exactly the XOR of its two threshold indicators. Summing gives the two marginal half-prefixes minus the rectangle prefix. The verifier reconstructs every pair, then validates the metric and all tight cell equations. At the rational lower trial it rescales the positive cell masses to total \(\gamma\) and uses the largest actual ratio of that new cut metric as its rational upper trial.

For integer hypermetric coefficients of total 1, any single cut contributes \(s(1-s)\le0\) with \(s\) the integer sum on its side. Thus the decompositions certify **all** such inequalities, in addition to the explicit pentagonal scans. They witness a CUT optimizer for each case. No uniqueness of all MET completions or extension to arbitrary `Stock` protocols follows.

**Independent separation** enumerates the \(2^{N-1}-1\) nontrivial cuts for rational inputs of 2 to 10 points. It maximizes total pair coverage subject to coverage at most the proposed distances. Equality gives an exact decomposition. Otherwise the dual pair prices minus the all-ones vector give a functional nonnegative on every cut and strictly negative on the input. This recovered five cuts at \(n=2,\gamma=1\) and accepted the rational upper witnesses for \(n=3,4,\gamma=1\). As a negative control the shortest-path metric on \(K_{2,3}\) gives pentagonal excess 2 and a verified separator against all 15 cuts.


## 5. Exact discrete mass and scaling

There are two distinct constants. Define \(C_n=\max_d n^{-2}\sum H_{ij}\) for the metric constraints before imposing any tariff. This is the rational average with limit \(43/48\). Door 8A defines \(c^*(\gamma,n)=\gamma^3\log(2)R/36\) as the coefficient of \(\rho^2\) in the sharp joint bound on \(x\). That coefficient uses the table in section 4. The maximum-mass lower bound \(t\ge\gamma/(n^2C_n)\) is sharp at \(n=2\) and strictly weaker at \(n=3,4\).

For \(n\ge2\), set \(k=\lceil n/4\rceil\). The discrete formula is

\[
 \boxed{C_n=1-\frac{n-1/2+\sum_{i=1}^{k-1}(n-2i)(1-4i/n)}{n^2}} .
\]

For \(4\mid n\) this simplifies to \(43/48-1/(2n)+1/(6n^2)\).

| \(n\) | 2 | 3 | 4 | 5 | 6 | 8 | 16 | 32 | 64 | 128 |
|---|---|---|---|---|---|---|---|---|---|---|
| \(C_n\) | 5/8 | 13/18 | 25/32 | 199/250 | 175/216 | 107/128 | 443/512 | 1803/2048 | 7275/8192 | 29227/32768 |

**Attainment.** Take \(a_i=\min(i/n,1/4)+\max(0,i/n-3/4)\). Use \(|a_i-a_j|\) on each row and \(1-|a_i+a_j-1/2|\) across rows. Cross prices are 1-Lipschitz in each coordinate, at least \(1/2\), and at most 1. These facts give every mixed triangle. Each within-row broken route has length \(1/2\), steps are at most \(1/n\), and the cross corners give the largest allowed premium. The local comparison budgets follow from the step bounds and \(H\ge1/2\).

**Upper bound.** Symmetrizing the grid preserves the budgets and can only increase the sum of minima by concavity. Write \(a_i=A_{0i}=B_{0i}\) for the averaged grid. Then \(a_i+a_{n-i}\le1/2\) and \(a_i\le i/n\). Each cell permits four upper bounds \(1/2+a_u+a_v\) indexed in this order by

\[
 (i,j),\quad(n-1-i,n-1-j),\quad(n-i,n-j),\quad(i+1,j+1).
\]

These use both vertical routes to both diagonal vertices. Put \(h=n-k\), \(w=n-2k\). Outside the square \(k\le i,j<h\), use the first route below \(i+j=n-1\), the second above it and their average on equality. Inside this square use weights \(((1-\lambda)/2,(1-\lambda)/2,\lambda/2,\lambda/2)\) with \(\lambda=(w+1)/(2w)\). For \(n=2\) the square is empty. All priced routes are tight on the sampled plateau. In the outer region this follows from monotonicity and \(a_i+a_{n-i}=1/2\) on that sample. In the inner region all four endpoint coordinates have price \(1/4\).

Write the weighted sum as \(n^2/2+4\sum_{i=0}^n r_i a_i\). Before mixing in the last two routes, \(r_i=n-i-1/2\) for \(0\le i<n\), \(r_n=0\), by counting the first-route cells with half a tie. Replacing the central square by the average of the first two routes sets \(r_i=n/2\) there for \(k\le i<h\). Mixing transfers \(\lambda w/2\) from \(r_k\) to \(r_h\), making them equal. Thus \(r_i=r_{n-i}\) for the central pairs. At \(n=2\) the only central index pairs with itself. Pairing the terms uses the broken-route cap for the shared weight and \(a_i\le i/n\) for the excess weight on the left. The excesses \(r_i-r_{n-i}\) for \(i<k\) are \(n-1/2\) at zero and \(n-2i\) elsewhere. Compared with all coordinates \(1/4\), the loss is exactly the numerator in the box. This also explains the half-unit endpoint correction. The verifier checks the priced routes, paired coefficients and equality for every \(n=2,\ldots,32\), plus 64 and 128.

Dividing by \(n^2\), the loss tends to
\[
 \int_0^{1/4}(1-2x)(1-4x)\,dx
 = [x-3x^2+8x^3/3]_0^{1/4}=5/48.
\]
Independently the plateau integral of \(|a(x)+a(y)-1/2|\) has contributions \(0,1/16,1/32,1/96\) from the center, four strips, same-side corners and opposite corners. Both give average **\(43/48\)**.

With \(\rho=6/(\gamma n)\), a cross ceiling 2 gives denominator 72. Adding both vertical routes gives \(2C_{ij}\le2\) and denominator 36. The mass bound gives denominator \(36C_n\), tending to \(129/4\). The actual sharp finite denominator is \(36/R\). All nine verified \(R\) exceed \(8/7\), consistent with Door 8A's uniform \(63/2\) denominator. The uniform theorem and fixed-margin continuum tariff in Door 8A involve additional arguments beyond these nine checks.

## 6. Replay and evidence

Run from this directory with the upstream checkout readable. The adapter searches ancestors for a repository root or a sibling `repos/quotient-lp-bounds`. The environment variable `QUOTIENT_LP_REPO` overrides discovery. All files for this study are staged here. No GPU, Lean invocation, upstream edit, push or PR creation was used.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
./check_door11.sh
python3 -I -B door11_benchmarks.py
python3 -I -B door11_benchmarks.py --native
```

The last two commands print fresh timings. [check_door11.sh](check_door11.sh) reruns the [standalone verifier](verify_door11_presolver_and_cut6.py) in all three modes, compares stdout byte for byte, checks for bytecode and writes [VERIFICATION.txt](VERIFICATION.txt). The verifier rebuilds the canonical [CERTIFICATES.json](CERTIFICATES.json) in memory, checks every proof and requires byte equality. The optional `--write-certificates` flag on that Python entry point is for deliberate regeneration. Numeric proof data use integers or fraction strings. Polynomial arrays are in ascending degree. A cut numerator is divided by the listed common denominator evaluated at the isolated root. Dual rows are indexed by the original grid, with `cell` suffix 0 or 1 selecting the diagonal endpoint. For LP cases, `additions` precede `blocks`. Both original and reduced witnesses include primal vectors and sparse dual prices. Indices start at zero.

| Check | Result |
|---|---|
| `-I -B`, `-I -O -B`, `-I -B -W error` | 3/3 exit 0, identical stdout |
| Common stdout SHA-256 | `3469bad21850e20850afc64f51712f4329c2710994ce105e7e1fd38d20d2d8a6` |
| Certificate SHA-256 | `38b928cfa924d3d7b65ebfbd3c213e2785f6806c194ee62f21bb48157e173aa8` |
| Source and filesystem audit | 0 bare assertions, 0 floating literals or conversions, 0 bytecode caches |

**Decision.** Keep the rule opt-in for model builders supplying tight covers or explicit path structure. The exact objective gate passed. A default speedup for the bundled networks is unsupported, and the lower-marginal implication in the brief is false. The projected tariff and CUT results are certified within the stated scope.

# VERDICT: DOOR11_PRESOLVER_AND_CUT6_PARTIAL_NO_TIGHT_BLOCKS_IN_BUNDLED_LPS
