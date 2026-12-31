# ASTRA-95 · Batch 5 second-look meta-audit

31 December 2026 · Ten local reviews · Exact replay on CPython 3.14.8

**0 MISSED_P0 · 1 MISSED_P1 · 8 SHARPENABLE_AUDIT · 1 VERDICT_CONFIRMED**

**Fix math0 #517 first.** Both full verifiers accept an eight-vertex witness under the seven-vertex label, a five-cycle under the four-cycle label and two swapped component descriptions. The published input itself passes the independent checks. No false headline theorem, invalid energy enclosure or broken original certificate surfaced. The strongest numerical improvement is an 80-dimension reduction in the length-25 distance-two ceiling.

One verdict per directory, with the highest severity taking precedence. A new counterexample to the validation contract counts as P1 even if the input in the release is correct. Corrections already requested by the prior audit are excluded from the missed counts. Improvements below compare against the corresponding bundle. I did no fresh global priority search, remote PR inspection or external posting.

## Evidence and scope

Workspace and shipping receipt paths are relative to the parent `pure_math_physics/` unless they begin with `replay/` or refer to this report's verifier. Paths to audit evidence are relative to each audit directory, named by the first column plus `_blinded_audit_r1/`. I used its `BLINDED_AUDIT_VERDICT.md`, relevant audit outputs and the original ASTRA report, verifier and data. The PR references come from the local shipping receipts. The old cache of sealed snapshots was empty here. Some reviewed copies survive under the audits. The ASTRA workspaces are pre-shipping trees and can differ from the sanitized PR versions. In particular, I compared the two affected FH checker hashes directly with the recorded PR hashes.

| Audit | Prior | Meta | Original workspace | Receipt / PR |
|---|---|---|---|---|
| classical_terwilliger | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra53_classical_codes_terwilliger_sdp` | quotient-lp-bounds #53 |
| fh3644 | PASS_WITH_FIXES | MISSED_P1 | `astra63_fang_huang_3644` | math0 #517 |
| flag_algebras | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra35_flag_algebras_exact` | math0 #507 |
| hr3519 | PASS | VERDICT_CONFIRMED | `astra57_hr3519_all_ranks` | math0 #514 |
| kagome_kitaev | PASS | SHARPENABLE_AUDIT | `astra39_kagome_kitaev_lti` | physics0 #42 |
| magnets_3d | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra45_3d_quantum_magnets_lti` | physics0 #44 |
| qec_terwilliger | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra56_quantum_terwilliger_grassl_sdp` | math0 #513 |
| quantum_codes | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra37_quantum_codes_sdp` | math0 #508 |
| spherical_codes | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra41_spherical_codes_sdp` | quotient-lp-bounds #52 |
| spin_liquids | PASS_WITH_FIXES | SHARPENABLE_AUDIT | `astra33_quantum_spin_liquids_lti` | physics0 #41 |

**Two kinds of evidence.** I ran `sha256sum -c --quiet SHA256SUMS` and the primary `python3 -I -B verify_*.py` in each workspace, adding `--jobs 2 --torus-check` for 33 and 39. For 53 I used a private copy because the verifier writes its report. The new report compared byte-for-byte equal to the existing one. All ten checks and all ten executions succeeded. `replay/NN.{out,err,status,seal}` records the primary runs. The independent script pins the ten manifest hashes, checks their 696 listed entries and pins primary stdout. Its numerical tests read original data without importing or executing any candidate or blinded-audit module.

The primary runs exercise each full submitted verification program. Independent recomputation is targeted. In particular it does not repeat the whole FH clique census, every SDP contraction, every spherical polynomial expansion or every large lattice block. The continuous mathematical reductions below still require proof review. Hashes bind a local version and cannot establish authorship or mathematical truth.

## 1 · Classical Terwilliger — SHARPENABLE_AUDIT

**Evidence.** `blinded_recheck_report.json`, `blinded_adversarial_probes_results.json`, `CLASSICAL_TERWILLIGER_SHIP_AND_HF_RECEIPT.md` and `verify_classical_terwilliger.py`, especially `Model`, `parity`, `contract` and `audit`. The read-only output and deep nesting problems were already called out. I preserved the original source.

**Checks.** The negative-anchor block uses the probability of the opposite pair minus the triple even when one anchor distance is forbidden. Dropping both terms in that case would change the dual. The shell objective is weighted by shell size. I verified all 101 LP optima by independent primal/dual evaluation, using the signed-pair expansion for Johnson eigenvalues, all 4,828 matrix PSD tests, the 71 distinct parameter count, 75 version-level floor improvements and all pair distances for 20 sharp witnesses via one-hot XOR. The primary reports 10,464 free orbits.

**Stronger consequence.** The local frontier table lists 682 at \(A(18,6)\). The bundle itself gives **680**. For the crucial `H2-17-6-odd.json`, `odd_dual()` reconstructs the signed-pair compression by counting reversed pairs, balanced integer distance caps and all 101 free coefficients. For each weight \(k\), the character sum of exactly 341 binary words is odd. Its square is at least one, giving \(341L_k\ge1\). The resulting upper value is

\[
1135625667094032221994708/3333333330793616206433<341.
\]

Any larger code contains a subcode of size 341. Now split a length-18 code by one bit and delete that fixed bit within each fiber. Each fiber has distance at least six and size at most 340. This improves the in-bundle entry only. The source ledger itself quotes better external ceilings.

## 2 · Fang–Huang 3644 — MISSED_P1

**Release evidence.** The prior referee's `review/referee_r4.json` records `--no-c8` and the original survey and witness digests. The verdict explicitly leaves the panel vectors unchecked. The files `review/work/verify_fh3644.py` and `review/work/independent_recheck.py` match the ASTRA63 files. Their SHA-256 values match `astra63_fang_huang_3644/FH3644_SHIP_RECEIPT.md` at [math0 #517](https://github.com/Foundation-0/math0/pull/517), commit `0e58178b57b67c2af227f897bd38c241d199846c`.

**Exact acceptance counterexample.** In a copy of `witnesses.json` make these edits, keeping `survey.json` unchanged.

~~~python
w["extras"]["seven"] = ["0123", "01234567", [0, 1, 2, 4, 8]]
w["panels"]["C4"] = w["panels"]["C5"]
w["long"]["AAA"], w["long"]["EEEEE"] = w["long"]["EEEEE"], w["long"]["AAA"]
~~~

| Field | What the supplied label requires | What both programs accept |
|---|---|---|
| `extras.seven` | \(C_5\sqcup K_2\), 17 omission masks, seven vertices, \(17/64\) | Four disjoint edges, five masks, eight vertices, \(5/16\) |
| `panels.C4` | Four edges, automorphism order 8, base success \(p^4\) | Five edges, order 10, base success \(p^5\) |
| `long.AAA` and `long.EEEEE` | Three two-edge paths and five isolated edges respectively | The two nonisomorphic targets exchanged |

The substitute matching construction is valid on eight vertices. Two omissions together remove at most two of the four disjoint edges. It cannot certify the asserted seven-vertex witness. The independent test verifies every ordered pair in both examples. The pair count changes from \(3542\) to \(3542-17^2+5^2=3278\).

**Reproduce directly** from this batch directory. The included `replay/fh/` contains the exact original checker sources and survey plus the mutated witness file. These are intentionally invalid test data.

~~~sh
(cd replay/fh && python3 -I -B verify_fh3644.py)
(cd replay/fh && python3 -I -B independent_recheck.py)
~~~

Both exited 0 with empty stderr and printed PASS at 3,278 pairs. Both original controls printed 3,542. Separate batch inputs in the order original, extra-only, panel-only, long-only, combined gave five ACCEPTs from each checker. See `replay/fh/*.batch` and `*.py.out`. The full no-argument runs above include the census. The result does not depend on the documented batch omission of the census.

**Root cause and fix.** In A, `check` forwards the extra tuple to `witness` without the required host shape. `panels` binds clique labels only. `long_cases` iterates values. B's `finite`, `bias_test` and `beyond` have the same missing bindings. Each checks internal consistency of a graph supplied by the input. A trusted external checksum rejects the changed file. The defect is in semantic revalidation after replacement or regeneration. Add independent target templates for every named panel, graph/component checks keyed by each long label, and require the seven-point target, host and omission rule up to relabeling. Require exact coverage and the total 3,542 as a secondary invariant. Add all three isolated mutants to both checkers' tests, regenerate the receipt and reseal. The two swaps leave the pair count unchanged. **No withdrawal of the disproof is indicated.**

**Main proof and upgrade.** The two matchings' union consists of alternating even cycles, paths and isolated vertices. Each \(2a\)-cycle uses a disjoint interval of \(a\) ladder columns. A snake through the unused columns splits into all remaining paths. The exact count \(I_{14}=2390480>2^{21}\) and the recurrence propagate strictly. The cutoff checks also recover 14 and 33. The primary checks 243 shapes, 41 degree cases and 47,132 census decisions.

The verdict says the Petersen example confirms the four-cycle hypothesis is genuinely needed. In fact the Fourier obstruction in report §4F holds **whenever \(J-e\) contains any even cycle** under the same edge-transitivity and \(n\ge |V(J)|+2\) assumptions. The saturation step works from every saturated point. Four copies of \(J\) therefore toggle any prescribed square. A cycle \(v_0,\ldots,v_{2r-1}\) is the XOR of squares \((v_0,v_{2i-1},v_{2i},v_{2i+1})\) for \(1\le i<r\). Chords cancel. The cycle is saturated and simultaneously forced to zero on the face of a copy of \(J-e\). For Petersen use the ten lexicographically ordered pairs of \(\{0,\ldots,4\}\), adjacent for disjointness. Permuting the five symbols is edge-transitive. The script excludes all squares and finds cycle \((0,8,2,6,1,9)\) after deleting the first edge. This extends the proof-method obstruction only.

## 3 · Flag algebras — SHARPENABLE_AUDIT

**Evidence.** `R4_parity.log`, `independent_recheck.log`, `MATH0_FLAG_ALGEBRAS_SHIP_RECEIPT.md`, report sections 2–5 and `verify_flag_algebras.py` functions `products`, `flag_index`, `stability` and `verify`. All 12 primary checks succeeded. The earlier F1–F6 cover hygiene and disclosure.

**Independent calculation.** For G₃ I recomputed all 5040 relabelings of every canonical mask, their signed bit effects, the extension orbits with pointwise fixed roots, and the scores from all 15 matrices. Orbit sizes account for all \(2^{21}\) labeled tournaments without overlap. Root mismatches contribute zero. I checked all 456 integer slack receipts and the first block after subtracting the prescribed rank-one form. Exactly ten models are tight, precisely the diamond-free ones. Of 128 signed circular words, 14 realize the target. This gives the lower value \(7/64\).

**Quantitative upgrade.** Let \(s_M\) be actual normalized slack and \(c_M\) the number of diamond four-sets. Replacing the binary bad-model indicator by the full incidence count gives

\[
\min_{c_M>0}35s_M/c_M=66534694309/829440000000>10/125.
\]

The 35 comes from \(\binom74\). A uniform four-subset of a uniform seven-subset is uniform in the host. The first-block contrast has conditional mean \(4[p^3+(1-p)^3]-1=12(p-1/2)^2\) with replacement. Conditioning on distinct extensions costs \(O(1/n)\) since the matrices and flag sizes are fixed. Thus the original inequality holds with the diamond coefficient increased by a factor exceeding ten,

\[
d_{G_3}+\frac{66534694309}{829440000000}d_\diamond
 +\frac{144}{1000n}\sum_v(p_v-1/2)^4\le 7/64+O(1/n).
\]

The coefficient is maximal for this pointwise slack comparison with the same matrices. I make no global optimality or finite uniqueness claim.

## 4 · Huang–Rao 3519 — VERDICT_CONFIRMED

**Evidence.** `audit_out/hr3519_audit_final.txt`, `audit_out/R4_own.json`, `HR3519_SHIP_AND_UPSTREAM_RECEIPT.md`, `claims.json`, report sections 1–9 and `verify_hr3519.py` functions `diversity`, `polygon`, `fine`, `finite` and `constants`.

**Adversarial checks.** Descent shifts the deleted point into every other point. Each selected degree can only increase. The one-step shadow of the complements handles the case of too many edges through the deleted point. At \(n=2k+3\), the complementary completion sizes differ by exactly three. The first visit to +3 under reflection is invertible at the first visit to −3. A deficient shadow gives a path never reaching +3. Two such paths allow a left shift to intersection at most two, contradicting the required four. The midpoint trace has nonnegative weight and equal completion counts, so it needs no division by a vanishing increment.

In the outside-degree estimate it is essential to use the correction only when \(R(q)>C\). The outside factor \(C+q-bc\) is nonnegative by the deletion estimate. The small-rank function is concave or linear in \(C\) on either side of the break, so both ends and the clipped break suffice. For ranks 5–11 I split at **all** intersections of supporting lines and the upper cap. On each piece I certified positive quadratic Bernstein coefficients, subdividing as needed. The middle coefficient is \(2f(1/2)-(f(0)+f(1))/2\) in unit coordinates. For 12–598 I checked the concave pieces at every bend and the last partial endpoint. All 594 stopping indices and the sign conditions passed. The spectral coefficient was recomputed from the eigenvalue ratios.

The infinite range begins at **\(k=599\), \(b=600\)**. Range reduction of log arguments to \([1,2]\) gives an atanh variable at most \(1/3\). The tail after degree 49 is below \(3(1/3)^{51}\). All six strict comparisons and the boundary slack hold. The logarithmic size comparison grows since \(19/500>1/b+1/(b+1)\). The last entropy split uses \(j+3>0.99b^{2/3}\) or \(j+3>0.49b\), so the smaller-order log term cannot reverse the strict signs.

At rank four the two-cover argument only needs a weak inequality at \(g=28,r=13\). The explicit ten-triple design gives sixth degree \(30>28\) at \(n=10\) and \(35<36\) at 11. Thus gap two fails and three suffices. The proof leaves the separate eventual gap-two threshold unspecified, as the prior review states.

## 5 · Kagome and Kitaev — SHARPENABLE_AUDIT

**Evidence.** `logs/independent.r1.out`, `logs/check_boundaries.out`, `PHYSICS0_KAGOME_KITAEV_SHIP_RECEIPT.md` and `verify_kagome_kitaev_lti.py` functions `plane`, `check_isotropic`, `sectors`, `tile_line` and `kitaev`. The full primary run included 6×6 and 8×8 tori and 184 PSD blocks. The plane identity uses \(D/6\) on Kagome swaps and \(D/8\) on honeycomb Pauli products, accounting for three versus two spins per cell. The halo uses isotropic contractions before restriction to a middle shell. Generic anisotropic sectors retain both parities. I independently reconstructed all 20 upper energies. Across honeycomb tiles only the longitudinal one-site moments can contribute. They need not vanish. The Klein point closes exactly at \(-3/8\).

**Audit correction.** The text below the blinded verdict's table equates nearest rounding with upward rounding. They differ for 12 of 20 entries. At \(q=-1/10\), the exact upper value is \(-2066127693271926161/4829407549405484400\). Its nearest nine-place decimal is \(-0.427822186\), below that rational. The outward value is \(-0.427822185\). All 20 original report ceilings are correct. The auditor used approximation marks and supplied exact fractions. Correct the audit sentence and keep the exact values for reuse.

**Integral upgrade.** Conditional on the same vortex-free energy formula as the report, the common pure-point energy for either sign lies in

\[
[-196824654693986708,-196824654693986707]/10^{18}.
\]

I used 400,000 terms and a forward substitution with bounded memory. In the report's notation start with \(b_0=c_0=1\), accumulate \(N_0\), and at step \(j\) add \(b_{j-1}\sqrt3/(8j-4)+c_jN_j\). Replace \(b_j=c_j+2jb_{j-1}/(8j-4)\). This leaves precisely \(b_jM_j\) unsummed. At the end \(0\le M_m\le1/(2m)\) by the log derivative of \(2\cos t\). The remaining series is bounded by \(1/(4m^3)\) from \(c_j\le1/(4j^3)\) and \(M_j+N_j\le3/j\). I rounded both recursions outward at scale \(10^{36}\), bounded π by alternating Machin sums and bracketed \(\sqrt3\) by integer square root. The signed denominator is treated outward. This check does not assume a smooth integrand at the zeros.

## 6 · Three-dimensional magnets — SHARPENABLE_AUDIT

**Evidence.** `logs/independent_summary.json`, `logs/attacks.json`, `PHYSICS0_3D_MAGNETS_SHIP_RECEIPT.md` and `verify_3d_magnets.py` functions `cover`, `spectrum`, `hexagons` and `trial`. The primary checks both the primitive cover and periodic counts. The extra column residual tests guard against leakage between signed-orbit subspaces. The independent pass sums the middle-shell dimensions over all 40 proofs, finding 455 blocks, 15,737 pivots and 32 zero pivots. For every motif through eight sites it builds the whole middle shell using \(4S_i\cdot S_j=2P_{ij}-I\), and verifies the shifted nullity without symmetry reduction. I retained the prior warning about the weak elementary comparison for the J rows.

**Optimized product states.** For the simple-cubic and FCC matching put \(x=2t/(1+t^2)\). Let \(A\) be the signed sum of off-dimer couplings per site. In the listed orders this is \(6j-5/2\) for Néel, \(-1/2-2j\) for stripe and \(-3/2\) for FCC type I. The checker enumerates signed displacements and removes the matched bond. Each spin lies in one dimer, so

\[
U(x)=-(1+2x)/8+A(1-x^2)/4,\qquad x_*=-1/(2A).
\]

All these \(A\) are negative and \(0<x_*\le1\). Every \(x_*\) is realized by \(t=x_*/(1+\sqrt{1-x_*^2})\). The resulting energy is rational even when the amplitude ratio is irrational. Thus the following are analytical upper bounds. A verifier requiring rational \(t\) would need an extension to ingest them directly.

| IDs | Optimized upper |
|---|---:|
| S00 | \(-31/40\) |
| S04, S08, S25 | \(-7/16\) |
| S20 | \(-259/520\), already attained |
| S30 | \(-201/440\) |
| S50 and F04, F06, F10, F13 | \(-13/24\) |

Ten of eleven files improve strictly. Repeated physical models are counted by file. None of these changes a lower certificate.

## 7 · QEC Terwilliger — SHARPENABLE_AUDIT

**Evidence.** `r4_runs/summary.txt`, `real_code_validation.log`, `QEC_TERWILLIGER_SHIP_AND_HF_RECEIPT.md`, report “Soundness from first principles” and `verify_qec_terwilliger.py` functions `moment`, `check_moment`, `check_box` and `witness`. The receipt records the requested swap-method attribution and input hardening.

The signed projector moment can be negative. In the rank-three control the 12 contributions of \(-1/27\) among 216 pairs give \(-1/486\). The verifier charges the absolute residual on signed orbits, allows the one-sided shortcut only for additive or diagonal variables, and rounds the shell denominator **down**, which enlarges the error budget. In the split equations a differing marked letter cancels on a differing occupied pair. The signed count therefore uses the remaining \(a+c\) positions for those marks. Rank-one purity is a separate state condition. The 68 feasible scalar points cannot be read as existence claims.

The primary checked 350 records including the integer boxes and conditional duals. I independently evaluated all 76 LP refutations by recurrence, tested all 1,166 stored SDP matrices, and checked all 85 constructions by direct span enumeration, symplectic commutation and transformed normalizer counts. The two principal stabilizer conclusions retain their scopes, \(k=2\) at \((14,5)\) and \(k\le5\) at \((17,5)\). The latter also follows from general \(K\le59\).

**Robust AME exclusion.** Each of the 28 swap contradictions yields a quantitative lower bound on marginal impurity relative to maximal mixing. Let \(p_j\) be mean purity on \(j\)-subsets of a pure state, \(r_j=p_j-D^{-\min(j,n-j)}\ge0\), and \(c_j=[x^j]\,(1-x)^t(1+x)^{n-t}\) for the file's minus count \(t\). Average swap positivity over all minus sets of size \(t\) to obtain \(\sum c_jp_j\ge0\). The ideal sum is \(s/D^{\lfloor n/2\rfloor}\) with the stored negative integer \(s\). Since \(r_0=r_n=0\),

\[
\max_{1\le j<n}r_j\ge\frac{-s}{D^{\lfloor n/2\rfloor}\sum_{j=1}^{n-1}\max(c_j,0)}.
\]

The script recomputes all 28 signed polynomials by successive linear factors. At \((n,D,t)=(12,3,12)\), \(s=-480\), positive interior mass 2046, so some subset of size at most six has purity excess **at least \(80/248589\)**. Complementary reductions have the same purity. This statement concerns pure global states.

## 8 · Quantum codes — SHARPENABLE_AUDIT

**Evidence.** `logs/independent_parity.txt`, `logs/stress_full.log`, `MATH0_QEC_SHIP_RECEIPT.md`, report Eqs. (1)–(11), `verify_quantum_codes.py` functions `shell`, `locality`, `moment` and `prove`. All 14 primary cases and 212 blocks passed. The prior priority downgrade to three provisional N2 rows is already in the receipt. The recorded stronger external length-19 comparison remains stronger than the new in-bundle value.

**Reduction checks.** Vanishing isometry branches use zero range projections, so the biased complement remains PSD at \(r=1\). The odd and preceding even Gram costs must both be charged to each odd shell. The independent script reconstructs the resulting residuals and all nine original contradictions. In the moment argument \(c(I_0-I_1 b)>t>0\) and \(M>0\) are separate sign requirements. The former licenses the lower square root replacement and the latter licenses substitution of the lower bound on \(L\). The shell-only length-11 gap is \(848/3375\).

**Sharper fourth moment.** Keep the report's \(a=1\) normalization for \(H=W_2\). Write \(z=\sum_{i<j}b_{ij}^4\) and \(S=\sum_i(\sum_j b_{ij}^2)^2\). Then \(0\le z\le1,\ S\ge2z\). The report's path term in weight two has squared norm at most \(2(4-3S+2z)\le8(1-z)\). The repeated-edge cofactor term has squared norm at most \(4z/3\), by the sum of pairwise products of the squared singular values on each edge. Retain their common dependence on \(z\) when applying the triangle inequality. The cross term is at most

\[
2\sqrt{(1-z)(32z/3)}\le(1-z)+32z/3.
\]

The weight-four squared norm is at most \(6(1-S+z)\le6(1-z)\). The scalar contribution is one and odd weights vanish by spin flip. Consequently

\[
\|H^2\|_2^2\le1+15(1-z)+12z=16-3z\le16.
\]

By homogeneity **\(D=4\)** replaces 5 in (7) and (9). The other two local constants are unchanged.

**New exact exclusions.** The thresholds below apply to all distance-two qubit subspaces. The last column is \(\lfloor10^9G\rfloor\) for the strictly positive contradiction (11).

| n | Original ceiling | First excluded K here | New ceiling | Scaled gap floor |
|---:|---:|---:|---:|---:|
| 19 | 121737 | 121736 | 121735 | 10468718 |
| 21 | 490511 | 490505 | 490504 | 1849697 |
| 23 | 1973833 | 1973811 | 1973810 | 611144 |
| 25 | 7934974 | 7934895 | 7934894 | 714923 |

I retained the original shell prices and tangent parameters. Recompute \(h,b,t,A,\psi\) at the new K. Replace \(\sigma\) by \(\max(\sigma,c_1^2/\psi_1)\), take \(u=\lfloor10^{12}\sqrt A\rfloor/10^{12}\) and use \(\mu=\max(\rho/p+MI_1,\sigma/r)\), checking \(\mu>\ell\). The completed-square cost uses \(16(p-r)^2h^2/((\mu-\ell)\gamma)\). All shell, rate, tangent and sign tests are repeated at the final K. A larger code would have a K-dimensional detecting subspace. No continuity or monotonicity assumption on the dual search is needed.

[Exact multipliers and gaps](replay/quantum_refinements.json) are checked in `quantum()`. As a separate cross-check I passed each weight dictionary to the original `prove` in memory, changing only the returned norm constant in `locality` to four. It agreed on each exact gap and checked 25, 27, 29 and 31 Gram blocks respectively. The new files are supplemental results. They do not change the shipped theorem pins or establish optimality.

## 9 · Spherical codes — SHARPENABLE_AUDIT

**Evidence.** `work/novel_mutations.out`, `work/r4/`, `QUOTIENT_LP_SPHERICAL_SHIP_RECEIPT.md`, report “Exact bound and normalization” through “Controls and geometry”, and `verify_spherical_codes.py` functions `assemble`, `correction`, `verify` and `obstruction`. The prior seal and attribution items are recorded in the ship receipt.

The diagonal triple contributes only \(F_0\), while repeated unequal vertices retain the \(k>0\) terms \((1-x^2)^k T_i(x)T_j(x)\). The repeated-pair and distinct-triple multiplicities give \((M-1)+(M-1)(M-2)=(M-1)^2\). Contact correction must multiply by \(s-u\) before averaging. The primary checks both polynomial identities on all 18 inputs. I independently checked all objectives and floors and PSD of B, F and both pair blocks per input. I re-evaluated all 11 LP obstructions through degree 64 and bounded every later degree by the two-step energy. At an atom \(-1\) the bound is exactly one. All square roots used for the tail cost are rounded upward.

**Strict LP separation.** Let \(m\) be the minimum of the first 64 values of \(1+\sum w_i P_k(x_i)\) and one minus the upward-rounded weighted absolute tail bound. Every row has \(0<m<1\). Scaling the off-diagonal masses by \(1+m\) leaves every constraint at least \(1+(1+m)(m-1)=m^2\). The LP lower objective becomes \(M+(M-1)m\). The smallest extra amount over the 11 inputs, multiplied by \(10^{12}\) and floored, is 4,064,967,961. Thus **each reported LP obstruction strengthens to more than \(M+1/250\)**. This improves a real objective separation. No code at that mass is implied.

**Larger cap at the same local bound.** In dimension five with \(s=12/25\), at most 15 neighbors can have radial product **at least \(\sqrt3/4\)**, improving the old \(23/50\) cutoff. The projected dot product is bounded by \((s-uv)/\sqrt{(1-u^2)(1-v^2)}\). Its derivative in \(u\) has sign \(su-v<0\) on the proposed rectangle since \(s^2<\sqrt3/4\), and likewise in \(v\). The maximum at the lower corner is \((s-3/16)/(1-3/16)=9/25\). This prevents identifications and the `s16` floor applies inclusively.

## 10 · Spin liquids — SHARPENABLE_AUDIT

**Evidence.** `logs/recheck_exit.txt`, `logs/recheck_mode1.stdout`, `PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md`, report sections 2–4 and `verify_spin_liquids_lti.py` functions `sum_rule`, `cholesky`, `semidefinite_ldl` and `tile_energy`. The 14 primary cases and 140 blocks passed including periodic checks. The earlier four fixes include the tie at \(27/40\) and the fragility of the comparison at \(4/5\).

The nonsingular routine charges every absolute off-diagonal residual to both incident rows. Its strict diagonal dominance makes the integer approximation to the Cholesky factor safe. The singular \(1/2\) control uses exact elimination. For my trial check I selected internal bonds by unordered coordinate pairs, including both diagonal orientations for Shastry–Sutherland and both triangular shells. Fixed weight and spin reversal eliminate the crossing terms. The independent swap-difference norm gives all 14 exact trial energies. The dimer control also follows by giving each adjacent triangle half the dimer coupling, yielding minimum \(-3/8\) per triangle at \(g=1/2\).

**Extracted threshold.** Evaluate each fixed SS witness as \(a g+b\). The first crossing of \(-3/8\) among the strictly decreasing lines comes from `ss_3_4.json`,

\[
g_*=\frac{11223529618243007}{15706160136742410}.
\]

For **every \(g>g_*\)** that tile has energy strictly below the dimer product, so that product cannot minimize the thermodynamic energy. Equality at the crossing proves only a tie of the two trial energies. The prior-art ledger includes an earlier, stronger outside variational result at \(697/1000\). This is a self-contained consequence of these files, with no claim to locate a phase transition.

## Reproduction and checksums

From the batch directory, keep the adjacent original workspaces and the included `replay/` evidence in place.

~~~sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_batch5_meta_audit.py > replay/isolated.stdout 2> replay/isolated.stderr
python3 -I -O -B verify_batch5_meta_audit.py > replay/optimized.stdout 2> replay/optimized.stderr
python3 -I -B -W error verify_batch5_meta_audit.py > replay/warnings.stdout 2> replay/warnings.stderr
cmp replay/isolated.stdout replay/optimized.stdout
cmp replay/isolated.stdout replay/warnings.stdout
wc -c replay/*.stderr
sha256sum verify_batch5_meta_audit.py replay/*.stdout
find . \( -name __pycache__ -o -name '*.pyc' \)
~~~

All three exited 0, stdout byte-identical, all stderr files empty, **PYCACHE=0** in the batch tree. A separate AST and instrumented run found no assertions, floating or complex literals, or floating or complex results from division or powers. The verifier uses standard-library imports only.

| Artifact | SHA-256 |
|---|---|
| [Verifier](verify_batch5_meta_audit.py) | `3127771ff1e6f9b5bbfd796d704d9b789ebe6969dabe8edc3d4dd34e3403cab2` |
| [Stdout, identical in all modes](replay/isolated.stdout) | `52afb89dca084cbc517b766eaa847d1cbcb81b0a49de9bcf4d9fb980788ba9e3` |
