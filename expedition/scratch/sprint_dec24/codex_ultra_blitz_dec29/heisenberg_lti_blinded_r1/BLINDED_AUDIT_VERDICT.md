# Blinded audit verdict

**Exact-rational spin-½ Heisenberg energy certificates · 30 December 2026**

## Overall verdict

**Hold the original verifier and correct the priority claims before merge.** The supplied numerical bounds stand. All energy comparisons below use the thermodynamic limit (TL) unless a finite system is specified.

| Question | Decision | Evidence |
|---|---|---|
| Mathematical validity of the supplied data | **PASS, 20/20** | Independent reconstruction from raw certificates proved 14 lower and 6 upper bounds. All three R4 outputs agree byte for byte. |
| Soundness of the original general verifier | **FAIL** | A signed projection can overflow and cause the verifier to accept an indefinite matrix as positive semidefinite (PSD). Three other malformed inputs were accepted. Negative tile dimensions failed only at a later indexing operation. |
| Verifier with [candidate_hardening_v2.patch](candidate_hardening_v2.patch) | **PASS_WITH_REQUIRED_HARDENING** | The tested copy passes 20/20 in each mode, 242 existing mutations, five required boundary cases in each mode, additional controls and 14 torus checks. The snapshot remains unchanged. |
| Priority of the lower bounds | **Revise the five square N1 labels. Retain five N0 labels.** | The square results improve earlier rigorous bounds at all five positive couplings, three printed and two obtained from published interpolation. Under the submission's definitions this is N2 relative to the search. The triangular N0 depends on including posted claims. |

The [literature record](literature_verification_complete.md) documents the live search, source locations and normalization. Neither mathematical validity nor priority depends on reproducing the original numerical optimization.

## Numbered findings

Line numbers in the second column refer to the unmodified snapshot. For F1–F5 and F7, `V` means `verify_heisenberg_lti.py` and the final column gives the corresponding lines **after** applying [the unified patch](candidate_hardening_v2.patch).

| ID and severity | Source | Witness or consequence | Required change |
|---|---|---|---|
| **F1 BLOCKER** | V 162, 183–197, 493–500, 559–584, 596–603, 211–244. `REPORT.md` 225–228 | `wide_indefinite` passed with a strictly negative Rayleigh quotient. The final Cholesky column test cannot recover an earlier lost coefficient. | V2 163, 190, 215–245, 500–504, 588–597, 609–616. Bound every signed projection prefix, check the fully shifted row before packing and the scaled row before multiplication, and check partial column norms before using a factor. |
| **F2 MODERATE** | V 776–783, 841–849 | `repeated_key` gives two values for `e_lb`. The verifier kept the final −3/8 and ignored the preceding zero. | V2 801–809, 818, 878–893. Both certificate readers use `object_pairs_hook=unique_fields` at every object depth and report input errors as failures. |
| **F3 MODERATE** | V 608–620, 716–726 | `unknown_coupling` adds `J3=[1,1]` to a square tile. It was ignored. Lower inputs also permitted omission of a zero coupling. | V2 621–638, 740–751. Require the exact fields for each kind and exact coupling dictionaries. Chain and square require J1 and J2. Triangular and kagome require J1 alone. |
| **F4 MODERATE** | V 41–42, 335–344, 620–621 | `boolean_permutation` substitutes `[false,true,2]` for the identity. Numeric equality alone treats those entries as 0 and 1. | V2 343. Apply `is_int` to every permutation entry before identity and ordering tests. Retain the exact integer tests for all other numeric fields. |
| **F5 MINOR** | V 722–727, 737–743 | `negative_tile` has dimensions (−4,−4) and product 16. Originally the area test passed, then an empty reflection map produced an index error. | V2 747–748. Check both dimensions are strictly positive integers and area is at most 16 before building any maps. |
| **F6 MODERATE** | `PRIOR_ART_HEISENBERG_LTI.md` 38–48, 86–112, 129–142. `REPORT.md` 20–24, 65–69, 79–83 | [Table 1](https://doi.org/10.5281/zenodo.25563872) already gives exact square TL bounds. [Remark 2](https://doi.org/10.5281/zenodo.25774407) provides the other two by interpolation. | Correct both documents using the comparison below. Cite the additional 2026 records and distinguish direct values, interpolation, numerical work and postings. This is a documentation change outside the verifier patch. |
| **F7 MINOR** | V 15, 259, 495–496 | With a set bit denoting up, floor of half the site count selects $m=-1/2$ on odd clusters. The stated $+1/2$ is equivalent by spin reversal. | V2 15 corrects the sign in the description. No calculation changes. |

### Arithmetic witness and proof of the repair

For the four-site square in [the witness](probe_inputs/wide_indefinite.json), $D=400,\ c_I=-200,\ e=-2$. The four edge swaps each have coefficient 100. The horizontal and vertical double swaps have coefficients $a=2^{63}-201$ and $-a$. A quarter turn exchanges them, so their lattice average vanishes. With $v=(|0101\rangle-|1010\rangle)/\sqrt2$, the horizontal product has expectation −1, the vertical product +1, and the four single swaps together contribute 200. The identity and energy shift add 600. Thus

$$
\langle v|(W-eI)|v\rangle=(800-2a)/400=-9223372036854775207/200<0.
$$

The unshifted projection coefficient $200-2a=602-2^{64}$ decodes as 602 in its own signed slot and subtracts one from the next. The original exit was 0. This disproves the general PSD check. It does not disprove the particular weak energy inequality $e_0\ge-2$.

1. **Projection.** Each expanded matching contributes once to one bucket per representative. Every partial bucket sum and every partial signed character sum in each column has absolute value at most $T=\sum_\pi |c_\pi|$, including columns later discarded. Requiring $T<2^{63}$ before packing makes the signed radix representation exact. The largest $T$ in the 14 inputs is **3,060,422,208** on the 13-site diamond. The witness has $T=2^{64}-2$. The guard is sufficient and conservative. It may decline a valid, very large input whose cancellations would fit.
2. **Diagonal and scale.** Write $D e_{\rm cell}=p/q$, $q>0$. The verifier applies $q$, the orbit lengths and the positive integer basis scalings after unpacking, then adds the diagonal term $o_a(qc_I-p)d_a^2$ in unbounded integers. No identity or energy shift is packed in step 1. Small blocks remain unbounded. Large rows must have maximum absolute entry below $2^{61}$ before packing and after positive scaling. Every nonzero value passed to the packer must also have magnitude below $2^{63}$.
3. **Gram products.** Before storing row $k$ of $U$, every updated column sum of squares must be below $2^{62}$. Cauchy–Schwarz then bounds the absolute sum of products for any prefix by less than $2^{62}$. The scaled matrix entries and the nonnegative shift are each below $2^{61}$ in magnitude. Every residual coefficient before decoding therefore has magnitude strictly below $2^{62}+2^{61}+2^{61}=2^{63}$. Reversed rows discard only higher powers of the radix. Reduction modulo the retained power preserves all retained digits. Adding the signed bias maps each retained coefficient into $[0,2^{64}-1]$ without cross-slot carry. Packed integers themselves have arbitrary precision. These checks cover the additions before each unpacking.

## Independent re-verification

[Independent verifier](independent_heisenberg_recheck.py) · [complete output with all input digests, dimensions, traces, tile energies and slacks](independent.base.log) · [optimized](independent.opt.log) · [warnings as errors](independent.warn.log)

All three R4 executions exited 0 with empty diagnostic streams. Their common output SHA-256 is `f712002cac2e31399c5b0df4f294895b09dbfd9cbc5bcaa516b04bbb773c1dbf`. Each row below is an exact **per-site** endpoint. The upper rows give the claimed outward rational endpoint, with the tighter evaluated Rayleigh quotient recorded in the output.

| Certificate | Sense | Exact fraction | Exact decimal | Independent R4 |
|---|:---:|---:|---:|---|
| `chain_J2_0p0_13site.json` | ≥ | -279623/625000 | -0.4473968 | PASS 3/3 |
| `chain_J2_0p0_aux_8site.json` | ≥ | -4563867/10000000 | -0.4563867 | PASS 3/3 |
| `chain_J2_0p5_majumdar_ghosh_3site.json` | ≥ | -3/8 | -0.3750000 | PASS 3/3 |
| `kagome_aux_star12.json` | ≥ | -2322261/5000000 | -0.4644522 | PASS 3/3 |
| `kagome_k14.json` | ≥ | -915439/2000000 | -0.4577195 | PASS 3/3 |
| `square_J2_0p0_b16.json` | ≥ | -3471839/5000000 | -0.6943678 | PASS 3/3 |
| `square_J2_0p0_upper_tile4x4.json` | ≤ | -2871627/5000000 | -0.5743254 | PASS 3/3 |
| `square_J2_0p25_b16.json` | ≥ | -184563/312500 | -0.5906016 | PASS 3/3 |
| `square_J2_0p25_upper_tile4x4.json` | ≤ | -1296797/2500000 | -0.5187188 | PASS 3/3 |
| `square_J2_0p55_b16.json` | ≥ | -1009067/2000000 | -0.5045335 | PASS 3/3 |
| `square_J2_0p55_upper_tile4x4.json` | ≤ | -2301569/5000000 | -0.4603138 | PASS 3/3 |
| `square_J2_0p5_aux_diamond13_6spin.json` | ≥ | -5175551/10000000 | -0.5175551 | PASS 3/3 |
| `square_J2_0p5_b16.json` | ≥ | -159417/312500 | -0.5101344 | PASS 3/3 |
| `square_J2_0p5_upper_tile4x4.json` | ≤ | -4690973/10000000 | -0.4690973 | PASS 3/3 |
| `square_J2_0p6_b16.json` | ≥ | -2521953/5000000 | -0.5043906 | PASS 3/3 |
| `square_J2_0p6_upper_tile4x4.json` | ≤ | -4520883/10000000 | -0.4520883 | PASS 3/3 |
| `square_J2_1p0_b16.json` | ≥ | -7705733/10000000 | -0.7705733 | PASS 3/3 |
| `square_J2_1p0_r44.json` | ≥ | -7698361/10000000 | -0.7698361 | PASS 3/3 |
| `square_J2_1p0_upper_tile4x4.json` | ≤ | -100283/200000 | -0.5014150 | PASS 3/3 |
| `triangular_t14.json` | ≥ | -58359/100000 | -0.5835900 | PASS 3/3 |

## Proof audit

**Operators and normalization.** With $S=\sigma/2$ and $J_1=1$, $4\mathbf S_i\cdot\mathbf S_j=2P_{ij}-I$, giving −3/4 and +1/4 in the singlet and triplet. Each term is a real multiple of one, two or three disjoint swaps. The factors commute and are self-adjoint involutions. A permutation only relabels the summands of total spin, so all allowed products commute with every total-spin component. This proof covers every accepted term. The sampled commutator checks alone would be insufficient. The independent calculation also exhausts each local support of size 2, 4 and 6.

**Translation and point-group averaging.** For a product of $r$ swaps, selecting $k$ spin-dot factors gives coefficient $2^{2k-r}$. The scalar part of $W$ cancels. A nonempty monomial orbit with $\nu$ members per translation cell has stabilizer size $|G_0|/\nu$ in the space group. Thus averaging rotations and summing cell translations distributes the orbit sum uniformly over its $\nu$ members per cell. The required sum is $\nu J$ on a target bond and zero otherwise. The independent verifier enumerates metric-preserving frames, expands every term and tests each translation class after the point-group average. Every residual is zero. Translation alone would leave 1,185 nonzero multi-pair classes on the triangular example. The point-group average is essential.

For $c$ sites per cell there are $N/c$ placements. The chain has one nearest and one next-nearest bond per cell. The square has two axial and two diagonal bonds. Triangular has three nearest bonds. Kagome has **six bonds for three sites**, and the shift is $3e_{\rm LB}$. On any sufficiently large periodic quotient all images embed injectively. With periodic bonds counted with their inherited multiplicities,

$$
\frac1{|G_0|}\sum_{g\in G_0}\sum_{t\ {\rm cells}}\tau_tg(W-ce_{\rm LB}I)
=H_N-Ne_{\rm LB}I\succeq0 .
$$

No independence of spin monomials is required. Identical coefficients suffice. Each removed boundary bond changes the minimum energy by at most $3|J|/4$. Tiling by boxes of side $\ell$ costs $O(1/\ell)$ per site plus a vanishing uncovered fraction, proving equality of open and periodic limits. The square 16-site clusters used here embed on the 10×10 torus. The direct torus tests on selected states are supplementary.

**Spin and spatial decomposition.** On the spin-$S$ component, an invariant operator acts as the identity on the spin irrep tensored with a matrix on its multiplicity space. Every allowed irrep contains weight 0 for even size or both weights ±½ for odd size. Positivity on one middle weight is therefore equivalent to positivity everywhere. The original and independent checks use opposite middle weights for odd sizes.

A cluster permutation must be induced by a lattice isometry and cell translation. Closure, distinct orbits and constant coefficients on them give invariance. A signed orbit vector exists exactly when its character is trivial on the stabilizer. Its squared norm is the orbit size. Distinct orbits are disjoint, and differing characters on a shared group element imply orthogonality. At even size spin complement commutes with every swap. For the order-eight reduction the verifier finds a group element mapping one sector onto its conjugate before counting the second sector. Equal spectra follow by unitary conjugation. The total dimension check excludes omissions. Positive diagonal scalings preserve inertia by congruence.

The independent decomposition constructs all signs for commuting involutions, checks orthogonality on every orbit and evaluates every middle-sector column. It checks covariance, symmetry and trace. In particular the 16-site square example sums to $1709+1590+1546+1590+1581+1590+1674+1590=12870=\binom{16}{8}$. The 13-site diamond gives $476+424+424+392=1716$. Direct middle-sector calculations with no spatial splitting gave ranks **1/3, 70/70 and 924/924** for the three-site chain, eight-site chain and twelve-site kagome star.

**Positivity.** For dimensions at most 24, the candidate uses exact rational $LDL^\top$, rejects negative pivots and nonzero tails at zero pivots, and reconstructs every entry. In a larger scaled block $A$ of dimension $m$, let $s=m2^{29}$. For each positive remaining diagonal $d_j$ of $A-sI$, $u_j=\lfloor\sqrt{d_j}\rfloor$ makes $R_{jj}=d_j-u_j^2\ge0$. Rounding an off-diagonal residual $x$ by $\lfloor(x+\lfloor u_j/2\rfloor)/u_j\rfloor$ leaves magnitude at most $\lfloor u_j/2\rfloor$, even for negative $x$. The code uses the conservative $h_j=\lfloor(u_j+1)/2\rfloor$. With zero-based indexing the row sum bound is $\sum_{i<j}h_i+(m-1-j)h_j\le s$. Hence $sI+R$ is symmetric, diagonally dominant and has nonnegative diagonal. This proves $A=U^\top U+sI+R\succeq0$. The signed arithmetic justification is given in F1 above.

The independent proof uses fraction-free Schur elimination for small blocks. For large blocks it subtracts integer weighted squares with pivot coefficient $2^{35}$. An off-diagonal remainder $r$ is supplied by $|r|(x_i+\operatorname{sgn}(r)x_j)^2$, charging $|r|$ to both diagonal budgets. All remaining diagonal budgets are nonnegative. The weighted column budgets stay below $2^{107}$, so every prefix dot product fits in a centered 112-bit digit by Cauchy–Schwarz. This gives an independent sum of nonnegative forms without the candidate's Cholesky shift.

**Upper bounds.** Each tile vector has positive squared norm, eight up spins and equal amplitudes under bit complement. The fixed weight forces every transverse moment to vanish. Complement reverses each longitudinal moment and thus forces it to vanish too. The six positive values of $\|S^+\psi\|^2$ in the independent output show why a singlet assumption would be incorrect. Between tiles the product-state expectation factors into zero one-site moments, including diagonal bonds. The independent verifier counts 24 internal axial and 18 internal diagonal bonds and evaluates $4S_i\cdot S_j=I-2(|01\rangle-|10\rangle)(\langle01|-\langle10|)$. Each normalized energy divided by 16 lies below its declared endpoint with strictly positive rational slack. Tiling tori of side divisible by four and taking the common limit proves the six upper bounds.

## Prior-art and novelty audit

The classification addresses the best lower endpoint for each object. Auxiliary checks and the six upper endpoints carry no separate priority claim. All values are per site with $S=\sigma/2$, unit nearest exchange and the bond counts above. The search counts a published inequality that can be evaluated directly at a coupling. N0 means an equal or stronger bound was located. N1 requires no earlier rigorous number found. N2 is the submission's term for an improvement over the comparable bounds found. This last category is needed because N0 and N1 alone do not describe the square results.

| Lattice and $J_2$ | Supplied | Earlier TL lower evidence | Claimed → reviewed |
|---|---:|---|---|
| Square 0 | −0.6943678 | [−0.678874405](https://doi.org/10.5281/zenodo.25023397), posted −0.6735290 | N0 → **N0** |
| Square 1/4 | −0.5906016 | −0.638375 by Remark 2. Combining the zero-coupling record with 0.40 gives −0.611702901875 | N1 → **N2**, interpolated |
| Square 1/2 | −0.5101344 | −0.5563 exact, also [−0.541429 numerical](https://doi.org/10.5281/zenodo.25526038) | N1 → **N2** |
| Square 11/20 | −0.5045335 | −0.5508 by Remark 2 at the midpoint of 0.50 and 0.60 | N1 → **N2**, interpolated |
| Square 3/5 | −0.5043906 | −0.5453 exact | N1 → **N2** |
| Square 1 | −0.7698361 | −0.7962 exact | N1 → **N2**, weak on 10×10 |
| Kagome | −0.4577195 | [−0.45188](https://doi.org/10.5281/zenodo.25721159), posted −0.446080 | N0 → **N0** |
| Triangular | −0.5835900 | Posted −0.568440 and −0.568445. [−0.584281](https://doi.org/10.5281/zenodo.25027064) and [−0.5967](https://doi.org/10.5281/zenodo.25643657) are weaker | N0 → **N0** with postings |
| Chain 0 | −0.4473968 | $1/4-\ln2\simeq-0.44314718056$ exact | N0 → **N0** |
| Chain 1/2 | −0.3750000 | −3/8 exact, attained by dimers | N0 → **N0**, equal |

The [21 December](https://doi.org/10.5281/zenodo.25504226) and [23 December](https://doi.org/10.5281/zenodo.25563872) versions already print all three direct square results. [The 30 December revision](https://doi.org/10.5281/zenodo.25774407) gives the interpolation in Remark 2. The relevant column is energy per spin, distinct from the cost of the sign problem. [Independent reconstruction](prior_square_exact.py) confirmed the four direction totals and all 126 positive leading principal minors at each of the six published couplings. A narrower search for separately printed rows found none at 1/4 or 11/20. First-tabulation language would have to state that limitation. [A further exact result](https://doi.org/10.5281/zenodo.25586773) of −0.531764 at $300429/524288$ is for a different coupling. No equal or tighter TL lower endpoint for the five positive couplings was located.

[Wang et al. 2024, Table XIII](https://doi.org/10.1103/PhysRevX.14.031006) gives −0.51462802, −0.50930924, −0.51136063 and −0.72475248 at 0.50, 0.55, 0.60 and 1. [Wang et al. 2026, Table 12](https://doi.org/10.21468/SciPostPhys.21.3.074) gives −0.510813, −0.504854, −0.505984 and −0.717637. Both include the Pauli factor 1/4 and use periodic **10×10** energies per spin. Neither table includes 0.25. The candidate minus the 2026 printed values is +0.0006786, +0.0003205, +0.0015934 and −0.0521991 respectively. These comparisons hold on that torus. A separate argument would be needed to transfer a finite-torus calculation to the TL.

**Evidence boundary.** The triangular claim is 0.01311 stronger than −0.5967 and 0.000691 stronger than −0.584281, yet 0.015150 weaker than the best declared posting located. The two stronger postings use the same per-site normalization and are linked in the [source record](literature_verification_complete.md). Their arithmetic was not independently replayed here. Excluding postings would remove the evidence for triangular N0. The kagome and unfrustrated square N0 decisions have separate archival support.

## Reproduction and ship readiness

The [portable test bundle](heisenberg_lti_recheck.zip) contains the two verifiers, original and expanded test suites, certificate and boundary inputs, and a checksum manifest. The [application record](patch_v2_apply.log) shows **13/13 hunks**, zero offsets, zero fuzz, zero rejects on a fresh copy in `patched_verify_test/`. The resulting source matched the intended file byte for byte. The [before](snapshot_before.log) and [after](snapshot_after.log) snapshot manifest checks match, as do all 20 copied JSON files.

| Item | SHA-256 |
|---|---|
| Original verifier | `52396e77387cf1ae3e656b3c3c146b1635aa88b5906ab28a115abc6730bacc15` |
| [Unified patch](candidate_hardening_v2.patch) | `5011feffb41a3475e5add287389ce36bfe9bd3ddbb3f5ba054ac963f6df4b9d9` |
| [Patched verifier](patched_verify_test/verify_heisenberg_lti.py) | `156f2262fc9e03a74889b32f94e46495925d35c90b347d4e9935d8b1fb6b21b4` |
| [Independent verifier as originally run](independent_heisenberg_recheck.py) | `7d1117d5098aa3fdc4ed83f563925f5886629d131632e63452fdbacd4ecef1fb` |
| [Portable independent verifier](patched_verify_test/independent_heisenberg_recheck.py) | `c2d0613166979a06490994c83e8447f0521e1fb8c3dc1970ec4ee9a7323f5050` |
| Candidate output before and after, each R4 mode | `6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52` |
| Independent output on snapshot and copied data, each R4 mode | `f712002cac2e31399c5b0df4f294895b09dbfd9cbc5bcaa516b04bbb773c1dbf` |
| [Patched mutation output](patched.mutations.log) | `5751d23245ccfb2527d98519106c512f62fcd531965065f18d43d7b59abbd472` |
| [Torus output](patched.torus.log), original and patched | `fddbe14cc2a395f1fba9ef7a0061c5d1bed63ef3a6a435460c846aa7b89f17bd` |
| [Original and patched boundary results](boundary_v2.log) | `4f8a59249222ae26115421b38139fe3d106b361fd9e365e823e62419ed04253d` |

Each R4 mode returned 0 on the full inventory, with empty diagnostics. The portable independent copy changes only the input directory at line 16 to the adjacent `certificates/`. The torus check now validates the certificate before the separate bookkeeping test, so it does more work than the original diagnostic.

| R4 mode | Original | Patched | Independent | Portable independent |
|---|---|---|---|---|
| `-I -B` | [20/20](candidate.base.log) | [20/20](patched.base.log) | [20/20](independent.base.log) | [20/20](portable.base.log) |
| `-I -O -B` | [20/20](candidate.opt.log) | [20/20](patched.opt.log) | [20/20](independent.opt.log) | [20/20](portable.opt.log) |
| `-I -B -W error` | [20/20](candidate.warn.log) | [20/20](patched.warn.log) | [20/20](independent.warn.log) | [20/20](portable.warn.log) |

| Boundary input | Original exit | Patched exits in the above order | Patched reason |
|---|---:|---|---|
| `wide_indefinite` | 0 | 1, 1, 1 | signed projection slot bound |
| `repeated_key` | 0 | 1, 1, 1 | repeated JSON key |
| `boolean_permutation` | 0 | 1, 1, 1 | permutation indices |
| `unknown_coupling` | 0 | 1, 1, 1 | upper couplings |
| `negative_tile` | 1, indexing error | 1, 1, 1 | tile |

The [torus input path](torus_boundaries_v2.log) rejected all five cases for the same reasons. The [portable boundary suite](patched_verify_test/check_boundaries_v2.py) also checked 25 additional rejections and one valid large unbounded diagonal. At the exact projection threshold the guard rejected. Two units below it, the calculation proceeded and found the true negative diagonal. The [portable log](portable.boundaries.log) matches the patched portion of the audit log. The original mutation suite retained all 20 positive controls and rejected all 242 mutations. Some rejection reasons changed, requiring an updated reference transcript.

### Conditions before merging into `Foundation-0/physics0`

These apply to the destination tree. The review made no merge or publication.

- [ ] Apply `candidate_hardening_v2.patch` to the matching original verifier. Confirm the patched digest above and retain all 20 original certificate digests.
- [ ] Bundle the portable `independent_heisenberg_recheck.py` with the certificates, independently of the candidate code. Include `check_boundaries_v2.py` and its `probe_inputs/` alongside the existing mutation suite.
- [ ] Update `PRIOR_ART_HEISENBERG_LTI.md` and `REPORT.md`. Replace the blanket N1 claim and cite [25504226](https://doi.org/10.5281/zenodo.25504226), [25563872](https://doi.org/10.5281/zenodo.25563872) and [25774407](https://doi.org/10.5281/zenodo.25774407). Add [25023397](https://doi.org/10.5281/zenodo.25023397), [25027064](https://doi.org/10.5281/zenodo.25027064), [25750641](https://doi.org/10.5281/zenodo.25750641), [25645573](https://doi.org/10.5281/zenodo.25645573) and [25214331](https://doi.org/10.5281/zenodo.25214331). Include §4.2 of 25586773, Remark 5.3 of 25526038 and the secondary kagome result of 24618645. Explain how postings enter N0. Document the signed bounds and the conservative rejection rule.
- [ ] Rerun both verifiers in all three R4 modes on the integrated tree. Require the two families of matching digests, no diagnostics, all 14 torus checks, all 242 original mutations, and the five required rejections with exit 1 for the stated reasons. Retain the additional boundary controls.
- [ ] Refresh the mutation transcript and manifest after integration. Verify all shipped digests from a clean copy. Release only once these conditions are met.
