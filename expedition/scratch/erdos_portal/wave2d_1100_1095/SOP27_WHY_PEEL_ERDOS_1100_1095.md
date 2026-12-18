# SOP-27 | Coprime divisor gaps and the binomial carry sieve

BEDROCK_MARKER=YES

## Scope and provenance, 18 December 2026

* The [live 1100 entry](https://www.erdosproblems.com/1100) restricts the third question to squarefree integers. The [Erdős–Hall paper](https://www.renyi.hu/~p_erdos/1978-26.pdf) addresses the divisor statistic. The [Erdős–Tenenbaum paper](https://tenenb.perso.math.cnrs.fr/PPP/div-consec.pdf) gives the explicit upper base $3\cdot2^{-2/3}$ from the Erdős–Simonovits argument. Its normal and maximal order results address the first two questions. [The subsequent literature survey](https://erdosproblems.ai/wiki/problems/divisors/E1100) points to the Fibonacci transfer from Chevyrev, Searles and Slinko. [Yi Yu](https://doi.org/10.5281/zenodo.24730631) gives $2F_k+k-3$.
* [farilyaz, open draft 1324](https://github.com/1337isnot1337/solved-conjectures/pull/1324), head 16f0dcf6f90ae09fc1716e0cb309d1285e86f63e, supplies the first seven values and a lower bound of 61 for eight. Consulted its main note and the separate growth, residue, carry and radix notes. Its 214580603 counts strict seven-atom chambers. Our larger search count is a relaxation. We did not run its enumerator. The first seven concrete examples are credited to the draft and its sources. The eighth witness and the upper bound are independently computed. No assertion of priority over unindexed work.
* The [live 1095 entry](https://www.erdosproblems.com/1095) requires $n>k+1$ and excludes factors equal to $k$. Ecklund–Erdős–Selfridge give the exponential upper bound. Erdős–Lacampagne–Selfridge, Granville–Ramaré and Konyagin successively improve the lower side, ending at $\exp(c\log^2 k)$. [Sorenson–Sorenson–Webster](https://doi.org/10.2140/obs.2020.4.371) give a sieve, computations to 375 and a heuristic. The growth prediction remains conjectural. The targeted check for a 2024–2026 Tao bound found no applicable theorem for this function, so none is attributed.
* [Ethan Yang's manuscript](https://github.com/ethn-y/erdos-1095-lean/blob/main/paper/main.tex) gives eventual comparison with the LCM. [Davis's classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1095-uniform-lcm/PROOF.md) and [the related submission](https://github.com/1337isnot1337/solved-conjectures/pull/1257) treat the exceptions. The eventual inequality, the list 2,3,6 and all 64 tabulated minima predate the present work. The relevant new comparison is a bound on the coefficient of $k$ in the exponent, including an arbitrary interval and simultaneous columns. This is a mathematical proof for external review.

## Operator transfer

Read COLLAB_SWEEP_1337_0THERNES.md lines 175–192, 247–264, 310 and 312. O06 supplies signed primitive normals and common translates. A flippable pair implies adjacency, but the reverse implication is unavailable. O10 from [0thernes](https://github.com/0thernes/erdos142-mrst-all-prime/blob/bc1decf57c303804575d6f3299f13d32f3135555/paper/main.tex) suggests covering prime powers by a bounded list of distances. Here the distances are affine forms in consecutive admissible indices. The Kummer residue inequalities supply the bridge.

The [quotient LP study](https://github.com/Foundation-0/quotient-lp-bounds) motivates a dual potential on the smaller prefix graph. Its edge inequalities telescope with the sign appropriate for maximisation. The [permutation-sums study](https://github.com/Foundation-0/math0/tree/main/projects/permutation-sums) supplies the permutation and independent evaluation pattern. The [covering code](https://github.com/Foundation-0/covering-min-modulus) and the [vendored project](https://github.com/Foundation-0/math0/tree/main/projects/covering-min-modulus) inform the independent full-period test. Reviewed OUR_ORGS_OPEN_PRS_INDEX.md and [116](https://github.com/Foundation-0/math0/pull/116), [117](https://github.com/Foundation-0/math0/pull/117). The binomial Newton polygon is horizontal, so the relevant datum is the change of valuation from an occupied unit point to its neighbour. Neither a Faulhaber slope nor an Artin–Hasse correction is an input to that identity. The transfers are mathematical and the implementations stand alone.

## Recursive Why-Peel

**L0. What must be bounded?** The first maximum ranges over infinitely many prime tuples. The second minimum ranges over many periods of local digit conditions. A record integer in either list alone gives no exclusion.

**L1. Why can the infinite variables be removed?** Logarithms turn the first comparison into a ternary normal, with common bits cancelled. For the second, Legendre's difference of three floors is exactly the indicator that the residue of the top index is smaller than the corresponding residue of the bottom index. Thus a local coincidence or exclusion has an exact integer representation.

**L2. Why do the reductions preserve coverage?** Merging old and translated masks is necessary because both suborders are identical. Reflection supplies the second half. Omitting some implications introduces only extra possibilities. For the carry problem the CRT product law holds over full periods. On short intervals, intersections of $j$ bad events cost at most $K^j/T$ in normalised discrepancy by disjoint residue lists. The short interval never uses an independence assumption.

**L3. Why is the score threshold sharp?** The cap on translated entries uses the old largest singleton. A suffix potential then relaxes all comparison history. Its dual inequality bounds the best continuation before any branch is discarded. All 128 surviving orders have score 63 and the common zero-sum trade below. A witness at score 62 is recovered by lowering the cutoff in a positive control.

**L4. Why does the analytic estimate improve?** Centre each bad indicator and truncate the exact product expansion at degree $d$. On a failed coordinate all terms with and without that coordinate cancel except at the truncation boundary. Orthogonality after squaring leaves a single shell. A fourth moment makes it negligible at $d=\lceil\mu+N^{5/6}\rceil$. The cost per omitted prime is twice its mean failure probability in the exponent. Omit precisely where the first-digit saving pays for this cost.

**L5. What is left after the reductions?** Strict positivity cannot sum to zero. A positive average of a pointwise minorant forces a witness. These elementary implications close the respective bounds. They do not control the optimal exponential base or the joint distribution of two minima.

BEDROCK_STOP=YES

## SOP-25 surprise inversion

**EXACT, 1100.** At offsets 15,33,61,83 every score-63 survivor requires
$$
0<[w(18)-w(33)]+[w(136)-w(19)]+[w(81)-w(134)]+[w(39)-w(88)]=0.
$$
Each bit has zero net multiplicity. This single equation excludes all survivors. The squarefree product 87199022572422827 attains 62. The first eight maxima are 1,2,4,7,13,22,38,62. A family for every $m=k-5\ge2$ has exactly $18F_m+16F_{m-1}+m-4-3(-1)^m$ pairs. The parity correction stabilises because beyond three low bits the possible prefixes are alternating or constant. The leading coefficient increases relative to Yu. The exponential base stays at the golden ratio.

**OBSTRUCTION, 1095.** For composite $k+2$ each maximal prime power in it forces the two admissible residues into $\{-2,-1\}$ and $\{-1\}$ respectively. Thus $(k+2)\mid D(D-1)$ for the difference $D$. The least composite fallback and the nested root sets in the proof restrict recurring exact ratios to $1/3,1/2,2/3,1,2$.

**Analytic bound.** For the centred polynomial in carry.md the cancellation reads
$$
\mathbb E[(1-B)P_d^2]/\delta=\Pr(B\le d)-\sum_p u_p(1-u_p)\Pr(B-X_p=d).
$$
The resulting integral saves $\gamma+\log(\pi/4)>1/3$. The 128-term rational lower certificate is $333704955/10^9$. The bound $1-\gamma-\log(\pi/4)$ on the upper exponential coefficient also covers every interval of the stated length and every window of $o(k)$ consecutive columns. One witness for all columns through $K$ has upper coefficient $2\log(3/2)$ and lower coefficient $1/2$.

## Future-Back Inversion

An order exceeding 62 would have to escape the exact comparison contradiction. Its realisable seven-atom projection would appear in the merge enumeration, each prefix would pay its actual score against a dominating suffix potential and it would therefore reach one of the 128 rows. This proves impossibility. At nine the projection count is a genuine new bottleneck. A profitable further test would be to bound the ninth extension before materialising all eighth orders.

To attain the conjectured $k/\log k$ scale in the sieve one would need the entire linear coefficient to disappear. The present proof pays positive density on every band with fractional part above one half and pays twice the failure mean on the others. Reducing only the fourth moment error cannot do that. For the ratio question a varying sequence of reduced slopes evades the fixed rational obstruction. Unbounded rises or arbitrarily deep falls need joint control over successive least survivors.

## Five-lens neighbour excavation

| Lens | Transfer | Second test and boundary |
|---|---|---|
| U-1, same object | Squarefree masks to comparative orders | Exact simplex cuts give 516 at five versus 546 relaxed orders. The maximum stays 13. Counting chambers and maximising the score are distinct tests. |
| U-2, dual | Prefix potential to four-row trade | Check continuation inequalities before pruning, then test normal balance by multiplying independent prime labels. A threshold-62 positive control detects excessive pruning. |
| U-3, transport | Binary shifts to five supplementary coordinates | Enumerate all 32 layers and separate wrap edges. Both parities need an endpoint check before the two constants extend. |
| U-4, representation | Residue wheel to polynomial expectation | Recompute local probabilities from actual binomial coefficients, then convolve the distributions independently. Complete-period identities alone say nothing about the first hit. |
| U-5, export | A short window of columns to every column through K | Only primes above two thirds of K can use the first quotient band uniformly by this argument. Smaller primes require a retained modulus or another test. |

## Reproduction and scope

[PR 171](https://github.com/Foundation-0/math0/pull/171), commit 945fce277caaaf9973e5273364ee048d42da2a26. The 13 changed paths lie under erdos_1100_1095/. The pre-publication and post-publication scans found zero overlaps with all 32 other open PRs at the time of the scans.

Three full searches gave identical transcripts, SHA-256 e20341371b31ac4d33430f172422647cd3fd2952b3126f8c4fb6ed4158396f40. The first used the compiled executable directly. The second and third used replay.py. The published Python verifier read one matching transcript per mode with python3 -I -B, python3 -I -O -B and python3 -I -B -W error. Outputs matched byte for byte, SHA-256 d9b138f85a9b97c18136224ac836f9127aa98e339f8eba56696ec3765bd8aa38. Per mode 5247 checks include 3778 independent checks, 25 executable source changes and 27 corrupted-input rejections. Only the 25 source changes count towards the mutation receipt.

The main C++ search uses integer types exclusively, with an optional unsigned-byte lane recurrence. A separate simplex implementation through five and the independent integer divisor and binomial checks share no project code. There is one implementation of the full eight-atom enumeration. A sanitised positive control recovered the eighth witness once at cutoff 62 from 512 surviving prefixes on its projected base. Analytic arguments are written proofs for review. No local formal build ran. Existing remote workflows are separate.

ERDOS_1100_1095_CERT.json is the published canonical byte sequence with sorted keys, compact separators and one final LF. SHA-256 efe5bca702bc894ea7dd6a6ef02adb9ce398759d6195e112b863b55ed9b50f72 is also in its sidecar. Both unrestricted growth questions and the limsup and liminf of the ratio remain OPEN_ASYMPTOTIC.
