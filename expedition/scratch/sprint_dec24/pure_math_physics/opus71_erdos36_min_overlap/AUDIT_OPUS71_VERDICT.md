VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 15 | P2: 5

# Independent audit of the minimum overlap study

The seven core results hold for the supplied data, with Theorem 7 interpreted as the convex-set statement at MANUSCRIPT.md:175–179 and its rational value controlling the comparison. I independently recovered all three trees, both step maxima, every mixture optimum, the pair and triple separations and the convex combination. Theorem 7's decimal expansion and the broader claims about all proof strategies need correction. The most consequential test failure was a verifier that silently omitted part of the integration domain.

## Findings

**P0 — none.** I found no failure of the central bounds or of the custody check. This is a mathematical and source audit with independent exact computations. No proof-assistant kernel or search history was supplied.

**P1-01 — Quantifiers.** MANUSCRIPT.md:21,145,175–191,198 and STUDY_REPORT.md:16,33–34. The theorem obstructs one convex relaxation valid throughout B, including convex lifts projected to the stated pairs. It does not establish an exhaustive choice of extra moments or widths below 2·10⁻⁶. Even wide cells can have a boundary through the centre, separating the witnesses. The moments are close, not fixed. The first two E values are 1/4294967296 and 67/4294967296. A separate proof at each exact triple, or a nonconvex argument, is outside this theorem. Neither 2333/7488 nor the wall value was proved to be the exact infimum over the respective continuum hull. Replace the claims of necessity with the precise requirement that no single convex case containing all the indicated graph points can prove the target by minimising sup M. The test at verify_erdos36.py:839–847 plugs in the centre, which does not implement averaging of the different quadratic deviations.

**P1-02 — Downward truncation of upper bounds.** STUDY_REPORT.md:3,26–27, MANUSCRIPT.md:25,196, verify_erdos36.py:35–36,762 and run_r4.py:30–31,89–93. The [public C₁b table](https://teorth.github.io/optimizationproblems/constants/1b.html) gives 0.380854836204745776345931 as an upper bound, strictly above the report's 0.380854836. The cited witness does not imply that last strict inequality. Use μ < 0.380854837 or the published outward bound, with its provisional status. Likewise the verifier's earlier fraction begins 0.38085857383457…, so use 0.380858574 for that comparison or explicitly indicate a prefix. The manuscript generally uses ellipses. The runner only looks for substrings and the verifier checks ordering. Neither establishes faithful quotation.

### P1-03 through P1-15 — Surviving adversarial mutations

I made 20 fresh changes separately in a temporary verifier copy with a local copy of the JSON. Each data change was injected immediately after loading at verify_erdos36.py:42. Indices below are zero based. Each run used the entire 57-check verifier under Python with -I -B and two jobs. All 13 survivors exited 0 with 57 successes, empty stderr and the baseline stdout digest prefix afb30d4a38a9. Each is one P1 as requested. Some demonstrate missing checks of metadata or proof safeguards even when the weaker mathematical statement remains true. The original manifest still detects a changed source file. These tests measure the verifier's checks independently of file hashes.

| P1 | Trial | Location in verify_erdos36.py | Change, observed weakness and proposed check |
|---|---|---|---|
| 03 | 02 | 343–352,722–727 | Reverse the vertex test from w < 0 to w > 0. Omits the actual interior maxima needed on 21 lower and 2 localisation leaves. Compare with a clamped stationary point on every leaf and test a strictly concave example. |
| 04 | 03 | 285–289,307 | Change rounding += 4 to += 0. The computed bath can lose its outward direction. Check coefficient intervals against independent π bounds. |
| 05 | 04 | 264–266 | Replace the 8·size·runs endpoint allowance with zero. Compare analytic primitive bounds against independent trigonometric intervals on nontrivial runs. |
| 06 | 05 | 30,750–764 | Add 10⁷ to even heights 16 and −17, subtract it at 17 and −18. Still legal and even, but the new maximum 0.38090760105223745… exceeds 0.380907440. Check the exact fraction and dimensions in place of the loose 0.38091. |
| 07 | 06 | 439–441,771–775 | Append eight copies of index 1 to the first n=2 support list. The distinct set still has size two, but arithmetic mask addition produces 19 instead of 3. The high bit goes undetected. Require length n, distinct integers in range and no mask overflow. |
| 08 | 07 | 733–737 | Append a copy of antisymmetric certificate 0. Six certificates pass despite the claim of five. Check exact counts and that every index is used. |
| 09 | 08 | 524–546 | Relabel the last n=5 triple dual row from m to slope. The catch-all branch interprets every unknown kind as an overlap. Validate kinds, arities and indices explicitly. |
| 10 | 09 | 493–511,789–791 | Reject pivots only below −1 instead of below 0. This would accept a one-entry matrix [−1/2]. Include indefinite and singular matrices with known inertia. |
| 11 | 10 | 32,836–844 | Move the a₂ centre to 0.3898440. The printed claim stays unchanged. Bind the centre to the theorem independently and test both faces. |
| 12 | 11 | 829–845 | Increase wall weight 0 by one. The total becomes 10000001 and the mean maximum becomes 535813734147161596605/1407375024290768355328. Check the exact total and maximum claimed in the proof. |
| 13 | 12 | 28,740–747 | Lower LOCAL to 0.380885. The checks still announce 0.38089. Check the threshold independently of the tested constant. |
| 14 | 17 | 378–382,701–704 | Start each right child at mid + (hi−mid)/2²⁵. The first split alone loses an open strip just above a₂ = 0.31835. Mixing f = 1/2 with the indicator of cos πx > 0 realises these coordinates. Verify child endpoints and parent coverage independently of the traversal. |
| 15 | 18 | 316,319,705–716 | Integrate ψ₊ on [−1,2] in place of [−2,2]. Lower certificate 35 has ψ(−9/8) > 0.3217, so this discards positive mass. Check the whole-domain mass with an independent enclosure, including asymmetric tail tests. |

**Seven rejected trials.** Each exited 1 on a reported false check with no exception. Trial 01 used the same split defect as 17 with divisor 1024 and failed lower and localisation (3 checks). Trial 13 appended 10⁶ to the localisation tree, rejected at lines 382,404–405,745–746 (2). Trial 14 replaced c[0]² by c[0] in line 300, failing all three trees (3). Trial 15 replaced psd_pair values at indices 0,1,9 by 1/2, 34844/70000, 387/70000, failing lines 799–800 (2). Trial 16 reversed the odd sine sign at line 288 (4 failures including lower coverage). Trial 19 changed the last lower frequency from 24 to 23 (line 703 failed). Trial 20 removed rise from the negative-cell test at line 250 (lines 719–721 failed). The full-suite criterion differs from mutate_erdos36.py:128–146, which runs one group and requires the named check to fail. Its 100/100 result remains accurate for the included list at lines 24–125.

### P2 findings

1. **Numerical transcription.** MANUSCRIPT.md:177. The fraction begins 0.3807185192272369002051135…, not 0.38071851927…. The strict comparison survives. Derive the decimal by integer long division.
2. **Error accounting.** MANUSCRIPT.md:102,203–214 and verify_erdos36.py:112–203,215–216,287–289,324–335,838. Positive runs use analytically integrated expressions with enclosed trigonometric endpoints. At an unresolved edge the code integrates the chord of the clipped raised endpoints, an upper bound. The fixed-point error budgets and the magnitude assumption behind +4 should be written down. The bath-floor diagnostic uses approximate cell moments and lacks an explicit outward correction, as does the wall proximity test. These diagnostics alone would not prove directed comparisons at arbitrarily small slack. Independent bounds below settle this instance.
3. **Hygiene.** MANUSCRIPT.md:196,203,218, STUDY_REPORT.md:29,47,53 and run_r4.py:24–27,72–75. The named search system AlphaEvolve occurs in a literature credit. It is an agent name, not evidence of use. For a strict tool-free text, cite the authors of [7] instead. The report retains task wording and an internal Axis 3 label. Remove these. The local replay command and Python version are reproducibility instructions. No authoring CLI or vendor attribution, home path or conventional tracking ID was found. The runner's finite denylist cannot certify unrestricted name hygiene.
4. **Attribution and novelty.** MANUSCRIPT.md:15–27,195–199,230–236 and STUDY_REPORT.md:3–4,10–18,51–53. The tags agree and disclaim priority, but “new content” should say provisionally identified results. Credit the older 0.380627425 explicitly to Wetch, as recorded by [MathWorld](https://mathworld.wolfram.com/MinimumOverlapProblem.html). Give a direct source for the older exact upper fraction at verify_erdos36.py:35. I could verify its decimal prefix but could not authenticate that fraction from the cited table. The table includes another similar prefix.
5. **Input validation.** verify_erdos36.py:40–42,218,274–301,396–411,459–475,769–776,787. The parser relies on well-formed data. Parallel arrays can be truncated by zip, duplicate keyed entries overwritten and pair diagonals overwritten without a separate diagonal check. Require unique keys and orbits, integer numeric fields, matching shapes, prescribed mode lists and valid positive denominators. The supplied inputs passed the independent checks relevant to the proofs.

## Independent mathematical verification

### Theorems 1–3 and the analytic reduction

MANUSCRIPT.md:5–11,33–45,49–102. Extend both factors by zero. A change of scale by two gives the stated normalisation. Extending the complement by one on the exterior of the unit interval would make the unnormalised supremum identically 1/2, attained at shift 1. For the intended problem, M is nonnegative, supported on [−2,2] and continuous since its translation difference is bounded by ‖f‖∞ times the L¹ translation difference of g. Hence the maximum exists. Bounded support makes every use of Fubini here legitimate. No continuity, variation, parity, step approximation or existence of a minimiser is assumed for f.

With u = t+x, integration against M averages a test function of u−t under f(t)g(u). Both masses are one and the first moments are E and −E. The second moments sum to 2/3, giving the first two nonconstant moments −2E and 2/3+2E². The complex transform is (a−ib)(s−a−ib), with real and imaginary parts sa−a²−b² and −sb. This fixes both signs in the certificate.

Expanding the branched squares at c cancels the quadratic remainders on adding weights −2u₂ for E and p_m for each branched Fourier coordinate. For an unbranched coordinate the discarded term is −p_m(t−z)² ≥ 0. Adding γ·(y−c) gives the linear functional and constant in lines 62–63. For all admissible f, ∫fΦ ≥ λ−∫(λ−Φ)₊. Combining with ∫Mψ ≤ max M ∫ψ₊ gives (1) including its stated signs. Each penalty is maximised at an endpoint or, for negative quadratic coefficient, a clamped vertex. The code implements this at verify_erdos36.py:274–321,338–353. All off-branch coefficients had the necessary signs.

Reflection sends (E,a₂,b₂) to (−E,a₂,−b₂). Complement negates all three. Each reverses M, so choose the sign of a₂ first and then of E, including zero ties. Bounding x by its positive part in the integral gives E ≤ 1/2. For any positive even frequency the positive half-waves of either sine or cosine have total length one and integral 2/π, also giving the negative bound. Thus no feasible point is lost by using R = 6367/10000.

**Independent arithmetic.** My separate integer and Fraction calculation read the JSON without importing the verifier. It used π = 4(arctan(1/2)+arctan(1/3)), 100 terms per alternating series and a floor to 40 decimal places. The total error is below 2·10⁻⁴⁰. On x = j/32768 I generated the trigonometric table by complex rotations through π/65536. Degree 12 cosine and degree 13 sine have next terms below 10⁻⁶⁰ at that angle. At scale 10⁴⁰ the initial component errors are below two units. Per rotation the Euclidean error grows by at most a factor 1+3·10⁻⁴⁰ plus five units from the approximate rotation and flooring. Over 131072 steps the component errors are below 10⁻³³ in real units. The closing residual in integer units was (−48908,−61471).

I reconstructed K, Φ and ψ from dyadic coefficients, using 30 decimal places for the Fourier coefficients of the integrands. Both Fourier absolute sums were checked below 1000 per integrand, and the original absolute sum is below 5. The π substitution in the odd terms costs less than 10⁻³⁸. Up to 48 coefficient floors, trigonometric table errors, at most 24 primitive divisions by m and final floors are covered by 10⁻²⁴ per value or primitive endpoint. For instance the table contributes at most 1000·10⁻³³ and coefficient floors at most 48·10⁻³⁰ before the primitive factor 2/(mπ) ≤ 1. The polynomial terms use exact fractions. I bounded curvature by 2|u₂| + (5/2)Σm²(|p_m|+|q_m|) for each integrand with its own coefficients. Recursive bisection started on the whole interval. I used the chord error Dh²/8, allowed endpoint errors in sign tests, charged two endpoint errors per positive primitive difference, and bounded mixed final cells by the trapezoid of positive upper endpoints including the chord allowance. The 10⁻²⁴ budget also absorbs the one-unit floor of the rise at scale 10³⁰.

**Cross-check of the shipped arithmetic.** At verify_erdos36.py:112–169,675–692 the recurrence and monotonicity checks alone do not certify a cosine table. Comparing all 32768 entries against every fourth independent rotation bounds their errors below 1.001 units at scale 2⁸⁰. The Machin value differs from the independent π by less than 0.216 unit at scale 2¹⁰⁰, within ±256. For lines 285–289, |p| and |q| as stored are at most 2799526838. The π uncertainty in 4p·2³⁰/(mπ) is less than 10⁻⁸ unit using π > 3. Each floor costs less than one more unit, so four per odd pair suffice. Lines 218–266 use π²/4 < 2.4675, charge the endpoint error in each sign test, use the larger signed reciprocal product and cover both primitive endpoints by 8·size per run since 2/(πm) < 1. The packed product at lines 88–102 has radix greater than ND², preventing carries. All these conclusions concern the supplied scales and coefficient sizes.

**Coverage.** My recursive prefix decoder checked legal split coordinates, strict interior midpoints, both children, complete consumption, every certificate index used and Σ2⁻ᵈ = 1 over leaves of depth d. The decisive argument is inductive. A node with interval [l,h] is the union of its children [l,m] and [m,h] in that coordinate with all others unchanged. Every shared face belongs to both. This also covers the degenerate a₂ coordinate in Theorem 2, which is never split. The verifier's stack at lines 365–382 processes those same closed children left first. A positive margin excludes the entire closed leaf, including its boundary. A count or a volume test alone would be insufficient.

| Result | Root in coordinate order | Certificates | Resolved / retained | Independent minimum RHS greater than | Shipped minimum greater than |
|---|---|---:|---:|---:|---:|
| 1 | [0,1/2] × [0,R] × [−R,R]³ | 45 | 203 / 0 | 0.000000248078 | 0.000000242998 |
| 2 | [0,1/2] × {0} × [−R,R] | 5 | 6 / 0 | 0.001531656 | 0.001531654 |
| 3 | [0,1/2] × [0,R] × [−R,R] | 19 | 118 / 92 | 0.000000539442 | 0.000000537259 |

**Theorem 1 holds.** The mode lists are exactly 1–24 and S = {2,16}, ordered E,a₂,b₂,a₁₆,b₁₆. The shipped mass bounds are all below 1.000001. On any feasible leaf (1) forces positive mass and a gap above 0.3806 greater than 0.000000242998/1.000001. This is uniform before taking the infimum. For indicators of n equal occupied cells among 2n, the grid formula gives M(n)/n ≥ μ directly. Identifying the limit uses the separately cited Swinnerton-Dyer result.

**Theorem 2 holds.** Use exactly 1–20 and S = {2}, setting a₂ = 0 and reflecting if needed. The six positive margins prove max M > 0.41. If f(x)+f(−x)=1 almost everywhere, twice the cosine integral equals ∫cos πx = 0. Also g(t+x) = f(−x−t) almost everywhere, giving (f∗f)(−x). This implication requires no converse.

**Theorem 3 holds.** With 1–24 and S = {2}, the 92 retained leaves have coordinate hull

[0,3/512] × [961417/2560000,515727/1280000] × [−19101/2560000,19101/1280000].

Every face lies strictly inside the reported bounds except the shared E = 0 face. For example 515727/1280000 = 0.40291171875 and −19101/2560000 = −0.007461328125. Thus the closed threshold ≤ 0.38089 is covered with no boundary leak. The hull need not be optimal or fully attainable.

### Theorem 4 holds

MANUSCRIPT.md:39–43,106–116 and verify_erdos36.py:88–102,750–765. My temporary Fraction script directly summed each signed lag without packed multiplication. For width h = 2/N each cell pair contributes a triangle (h−|t−(j−i)h|)₊ times the product of the two heights. Thus on [kh,(k+1)h] the sum interpolates exactly between consecutive lag values. The endpoints ±2 give zero. This covers all real shifts.

| N | Minimum / maximum numerator over D = 2⁴⁰ | Numerator sum | Maximising k | Exact maximum |
|---:|---|---:|---|---|
| 1200 | 18618 / 1099511627776 | 659706976665600 | −246 | 8633597276311755431699483/22667359117774297025740800 |
| 160 | 0 / 1099511627776 | 87960930222080 | −44,44 | 4604888387070102497298769/12089258196146291747061760 |

Both sums equal ND/2. The values begin 0.38088236178963782337… and 0.38090743967549709883… and are strictly below 0.380882362 and 0.380907440 by rational comparison. The first maximiser is t = −41/100. I found 819 lags within 10⁻⁷ and maximum reflected height difference 24239131713/68719476736 > 0.35. The 160 heights are palindromic.

### Theorem 5 holds

MANUSCRIPT.md:120–145 and verify_erdos36.py:418–456,768–783. For each listed support I checked distinct indices in range, size n and positive weights summing to one. I formed histograms by enumerating a in A and b in its complement, incrementing b−a. Reversal splits each support weight equally and symmetrises both signs. The listed supports alone need this interpretation, including the hand example. I separately recomputed the continuous step overlaps at every grid shift. All dual vectors have 2n−1 nonnegative entries and twice their sum is one. The printed n ≤ 6 weights agree.

| n | Support before reversal | Sets enumerated | Sets attaining dual minimum | Primal maximum = dual minimum | Continuous maximum |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 6 | 4 | 3/4 | 3/8 |
| 3 | 2 | 20 | 10 | 1 | 1/3 |
| 4 | 4 | 70 | 14 | 47/36 | 47/144 |
| 5 | 5 | 252 | 16 | 27/17 | 27/85 |
| 6 | 7 | 924 | 16 | 411/218 | 137/436 |
| 7 | 9 | 3432 | 32 | 991/452 | 991/3164 |
| 8 | 9 | 12870 | 30 | 2333/936 | 2333/7488 |

For every A the dual weighted sum of signed overlaps is at least the tabulated minimum. Taking expectations and bounding a weighted mean by its largest term proves optimality. A cell has width 1/n, so each signed grid expectation scales by exactly 1/n. The zero lag vanishes for indicators, and common knots preserve affinity under averaging. Thus the n=8 convex combination proves part (b), with 2333/7488 = 0.31156517094… < 0.31157. The averaged M need not equal the overlap of the averaged f.

### Theorem 6 holds

MANUSCRIPT.md:147–171 and verify_erdos36.py:459–554,786–806. Complement averaging symmetrises the signed expectations and sets marginals to 1/2. Then E M_k is the sum of 1/2−x over the k-th diagonal. The row sum n/2 follows by multiplying the fixed cardinality by a membership indicator and averaging. The four triple inequalities follow by taking expectations of the displayed Boolean inequalities for all choices of distinguished vertex. The separate subadditivity proposition correctly keeps the intermediate point in the interval for like signs. For the opposite signs 3/2 and −1/2 the indicator example gives 1 > 1/2+0.

My Fraction script independently reconstructed the symmetric reversal orbits, checked all bounds, diagonals and row sums, and computed the diagonal objectives. The three pair-only values were 13/10, 19/12 and 15/8. The n=5 covariance witness gives 111089/70000 < 27/17 and a minimum triple slack of −1287/35000.

For that witness I computed every nonempty principal determinant of X−J/4 by exact rational elimination. All 1022 proper principal minors were positive and the order-10 determinant was zero. The leading order-9 determinant was 3865942870767601157/60025000000000000000000000000000000000. Thus the leading block is positive definite by Sylvester and the full covariance is PSD of rank nine, as required by the all-ones null vector.

I independently expanded the printed n=5 dual using the zero matrix and the 25 off-diagonal reversal-orbit basis matrices. Moving every right side to the left gives precisely

27/17 − ω + (2/51)x₀₉ + (2/17)x₁₈ ≤ 0.

All inequality weights are nonnegative and the overlap weights sum to one. This forces ω ≥ 27/17. All 480 triple slacks for the n=5 triple witness are nonnegative with minimum zero and the objective is 27/17. The true mixture attains it as well. At n=6 all 880 slacks are nonnegative with minimum zero and the maximum is 111/59 < 411/218. As an extra check, the n=6 covariance has a positive definite principal block on indices (0,2,3,4,5,6,7) with final determinant 2025/19909211878552 and zero complementary Schur matrix. This last PSD check is stronger than required for (c).

### Theorem 7 holds in its specified convex-set formulation

MANUSCRIPT.md:175–191 and verify_erdos36.py:826–848. The JSON contains 30 legal rows of 64 heights over 2²² and 30 strictly positive integer weights totalling 10⁷. Each mass is exactly one. I integrated x by cell midpoints and the two waves by endpoint sine and cosine differences divided by π, using the independent rotation enclosures above. Even allowing 10⁻²⁸ per moment, the largest absolute deviations from (0,0.3898434,0) are respectively below 2.05·10⁻⁸, 3.37·10⁻⁸ and 2.85·10⁻⁸. This certifies the open box with ample slack.

Reversal preserves B. Give each original and its reversal weight wᵢ/(2·10⁷). Direct rational lag sums put the maximum at k = ±2, hence t = ±1/16. The common grid makes this the continuous maximum. It equals

214325472665603890063/562949953421312000000 < 38072/100000.

The smallest individual maximum is 30107555103851/70368744177664 > 0.4278. Convexity alone includes the averaged pair in every C of Theorem 7, without a closure assumption. For a single common ψ, averaging the premise gives ω∫ψ₊ ≤ ∫M̄ψ ≤ sup M̄ ∫ψ₊, so a positive denominator excludes 0.38072. The same obstruction applies to jointly convex feasible sets minimising sup M and to convex constraints on jointly averaged correlations with compatible lifts. The pair need not be a graph point. No upper bound on μ follows. The quantifier limitations in P1-01 are essential.

## Sources, hygiene and custody

I checked public literature and summary entries for attribution separately from the computational evidence. [White's Theorem 1 and bibliography](https://arxiv.org/pdf/2201.05704) support 0.379005, the Swinnerton-Dyer attribution and the older paper citations. The PDF text search did not find 0.380096. [Haugland's 2016 paper](https://arxiv.org/pdf/1609.08000) gives 0.3809268534330870, consistent with 0.380927. [Georgiev et al.](https://arxiv.org/abs/2511.02864) matches reference 7. The [C₁b table](https://teorth.github.io/optimizationproblems/constants/1b.html) supports the reported 0.38076031 lower entry, the older 0.38059 three-moment search, 0.380924, the use of triangle and subadditivity cuts, Ercan's retained box and Sonny's 91-atom ceiling below 0.3806434808813632 with the quoted DOI. These are attribution checks only. The [registry's qualification](https://teorth.github.io/optimizationproblems/) matters for starred results.

N0 for 1 and 4 and N0 in kind for 3 are conservative. N1_prov for 2, 5, 6's values and 7 is reasonable in the stated limited-search sense. The cuts and mixture principle have acknowledged antecedents. I found no basis for asserting priority. I used no external witness files, code or certificates in the replay. An artifact review cannot authenticate what the authors read, the random starts, the generation history or the unprovided optimisation experiments.

An independent AST scan of all three programs found zero bare asserts, floating or complex literals, float or complex names and true divisions. The strict JSON parse rejected no fields and found no duplicate object keys, floating literals or nonfinite numeric constants. Gate probes in run_r4.py:28 are strings. Prose decimals represent written thresholds and approximations. No evidence of hidden input dependencies was found.

I ran the following in the read-only snapshot with CPU only, bytecode disabled and C locale.

```
sha256sum -c SHA256SUMS.txt
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

The first check preceded all tests. The last followed the independent scripts, mutations, direct mode comparisons and deletion of the private scratch directory under /tmp. Both passed 7/7 for MANUSCRIPT.md, R4_RECEIPT.json, STUDY_REPORT.md, erdos36_certificates.json, mutate_erdos36.py, run_r4.py and verify_erdos36.py. The SHA-256 of SHA256SUMS.txt remained 23e0415e18eb58f7e8ca8fc906339be6c24991211b9069ea8c71bed193dd658c. The snapshot had zero `__pycache__` directories and zero .pyc files at completion.

Python 3.14.8 returned exit 0 for R4, 57/57 checks, 100/100 included mutants killed, 0 survivors, 0 misattributed, 0 exception-only, 0 invalid and 32 usage tests. I also ran the verifier separately under -I -B, -I -O -B and -I -B -W error. Both direct byte comparisons with the first output succeeded. All three stdout SHA-256 values were afb30d4a38a9700827f3fdc010b68826efab733857bc1eb3fa403c01ab427d5e. The receipt and checksum comparison at run_r4.py:166–170 succeeded. No file inside the snapshot was modified. All scratch scripts, copies and logs were deleted.
