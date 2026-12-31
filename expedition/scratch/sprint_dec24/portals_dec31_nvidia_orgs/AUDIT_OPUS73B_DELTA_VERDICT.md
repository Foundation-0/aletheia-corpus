VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:3

# Focused delta audit of Spin(3), chirality and F2 homology

The submitted bundle reproduces. The degree search, quartic correction and general disc argument withstand independent checks. **One central formula restatement can still contradict the computation in a newly sealed bundle.** The three P2 findings concern the scope of two mathematical claims and error handling in the writer. I found no counterexample to the main invariant identities, degree bounds or homology results.

## 1. Closure of the seven prior findings

Line references use the original snapshot. M denotes `MANUSCRIPT.md`, S denotes `STUDY_REPORT.md`, V denotes `verify_spin3_homology.py`, A denotes `mutate_spin3_homology.py`, R denotes `run_r4.py`, C denotes `spin3_chirality_homology_certificates.json` and J denotes `R4_RECEIPT.json`.

| Prior ID | Status | Evidence and assessment |
|---|---|---|
| P1-1 | CLOSED | R:43–60,122–149,280–284,297–306,394–397 and J:3–48. Only generic path, email, character and prose punctuation checks remain. The import sets constrain standard library dependencies. The provisional zero row for the receipt is followed by a real scan of the serialised candidate. Check mode requires the stored bytes to match. |
| P1-2 | PARTIAL | V:2512–2533,2542–2653,2656–2697,2700–2734 bind all 15 theorem blocks, the full S:9–24 table and the main formula lines. M:16–19,23,25–28 and S:66 have digest coverage only. See finding 1. The search and all 13 refusal tests are genuine at V:1877–1968,2450–2456, C:120–126 and A:151–161,249–264,314–315,474–531. |
| P2-1 | CLOSED | M:228–246 and S:57 give a general argument. V:708–758,2184–2272,2275–2316 tests the actual discs, four invalid complexes and the chain maps. The boundary and the single-triangle case cause no gap. |
| P2-2 | PARTIAL | M:118–120,131–133,179–194,206–210 correctly state the four requested qualifications. S:15,19,21,47–49 and V:1942–1968,2020–2029 support them. M:20 drops the odd-sum condition when restating Theorem 7. See finding 2. |
| P2-3 | CLOSED | M:7–9,20–22,149–163,192,288 and S:16–17,45–46,93 distinguish the established mechanisms from the provisional ladder, normalisations and correction. V:1769–1804,1807–1852 checks the factor. I checked the cited version and independently contracted both clouds below. |
| P2-4 | PARTIAL | A:392–418,426–432,557–575 and R:190–237,316–338,372–403 handle ordinary test failures, preserve per-mode diagnostics and stage the seals. R:198,378,384–390 leave uncovered filesystem failures before and after publication. See finding 3. |
| P2-5 | CLOSED | M:81–94,167,224,258–260,278 and S:55–56,85,89 agree with V:1258–1308,1365–1386,810–819,1667–1688,2020–2102,2349–2371,2482–2505 and R:263–266. Signed slopes, minima, denominators, comparison modes and finite scope all check out. |

## 2. Independent replay receipt

The eight regular files were mounted read-only in an isolated CPU-only environment with a private temporary filesystem and no network access for the submission. I used CPython 3.14.8, `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. The runner added its specified optimisation and warnings modes. All fault injections used volatile copies or in-memory data. The original manifest SHA-256 was `b61ba1e39e3c76eac1f4f414d20c2df0380f3b1411befe4b7cf706cc88c11be9`.

| Test | Observed result |
|---|---|
| `sha256sum -c SHA256SUMS.txt` | Exit 0 before and after replay. All seven entries OK, including the receipt and certificate. |
| `python3 -I -B run_r4.py --check --jobs 2` | Exit 0, `R4 CHECK PASS`. Receipt and checksums identical. Plain, optimised and warnings-as-errors outputs agreed for verifier text, verifier JSON and mutation JSON. |
| Exact sizes | 41 checks, 52,968 cases, 160 facts. I separately summed the 41 check counts and counted the resulting fact dictionary. R:39–42,239–261 and J:139–185. |
| Perturbations | 190/190 rejected, comprising 80 data, 63 source and 47 text changes. SURVIVED 0, BAD_ANCHOR 0, EXCEPTION 0, MISATTRIBUTED 0. No uncovered checks. J:77–93. |
| Fresh writes | 13/13 refused by the suite. A separate run without pre-existing seals also refused 13/13. J:49–53. |
| Hygiene | `PYCACHE=0`. No cache directories or bytecode files in the snapshot on final inspection. |

### What the refusal tests actually establish

A:445–471 distinguishes a failed condition at the assigned check from an exception, survival, wrong attribution or missing anchor. A:482–488 runs a preliminary in-memory test. Any result other than rejection returns immediately **without earning a rejection**. For each remaining case A:489–509 copies the six inputs, makes one on-disk change, installs sentinel seals and invokes the copied runner with `--write --jobs 1`. Success for the test requires exit 1, empty stderr, preserved sentinel bytes, only the new failure file and the designated first failure from that file. R:198–206 executes the changed verifier before any seal comparison. A:525–531 requires exactly 13 rejections. An old checksum mismatch cannot satisfy the test.

I extracted the edits from the source syntax tree and independently invoked each changed runner in a fresh directory, skipping the preliminary judge and omitting both sentinel files. Every subprocess exited 1 with empty stderr, a verifier status of FAIL and only `R4_FAILURE.json` added.

| Edits in the submitted files | Count | First failure |
|---|---:|---|
| M:179 and S:19, weaken 7 to 5 or 9 to 7 | 4 | `theorem_statements` |
| M:71 and S:11, change the Jacobian factor to 4l(2l+2) | 2 | `theorem_statements` |
| M:258 and S:24, replace cycle weight 1 by 3 | 2 | `theorem_statements` |
| M:147,153, replace 12 by 13 in the cluster row or the formula | 2 | `theorem_statements` |
| V:1906,1914,1908, start at the claim, compare the minimum to itself, or suppress hits below the claim | 3 | `p2_min_degree` |

### Search and text integrity

I inspected all three Python sources, including parsed literals, concatenation expressions, recursively compiled string and byte constants, regex call sites, module tables and the dynamic mutation loader at A:360–372. I found no private, project or vendor vocabulary lists. An independent byte scan of all eight files found ASCII throughout and no home paths or email addresses. R:281 is a placeholder for the self-referential row. R:297–301 actually checks it.

The theorem checker renders 33 blocks and requires each as whole lines exactly once. The 15 manuscript headings are separately counted. The report table includes both rows for Theorem 8. Formula sources include V:1127–1138,1156–1158,1230–1250,1604–1619,1738–1755,1823–1852,1939–1959,2255–2272,2350–2371. The fixed number 4 for the cited expression is a literature input at V:1804. The coefficient 3 is independently measured. I recomputed all 17 manuscript and 7 report section pins, each the first 16 hex digits of SHA-256, and verified complete section coverage. These pins check text identity. The remaining distinction between text identity and computational agreement matters for finding 1.

V:1905–1916 reads every odd index 1, 3, 5, 7, 9, 11, including those above the first hit. The claimed value enters only the final comparison. V:1921–1938 compares complete dimensions and empty lists, checks every lower zero, plants a positive entry at each forbidden degree, tries false claims and deletes the first hit. The shifted loop failed the coverage check. Self-comparison and pre-filtering each missed the planted degree-1 invariant and were rejected.

I independently generated the character using the logarithmic derivative of the graded product. A degree-j generator has weights i−k for all triples of nonnegative exponents summing to j. I omitted j=1 for centred clouds. Starting from H₀=1, I accumulated nHₙ as the sum of j·z^(r(i−k))·H_(n−rj) over these triples and positive r with rj ≤ n. Weight zero minus weight one gives the following free-algebra dimensions, agreeing entry by entry with C:121–124.

| Origin | Degrees 0 through 11 | Empty lower odd degrees | First hit |
|---|---|---|---:|
| Fixed | 1,0,2,0,7,0,23,3,77,32,261,181 | 1,3,5 | 7 |
| Centred | 1,0,1,0,3,0,8,0,22,4,62,22 | 1,3,5,7 | 9 |

Averaging a homogeneous lift over SO(3) gives the lower bounds even with finite-point relations. The four-point witnesses supply attainment. For the fixed-origin triangle I independently summed det(x,y,z)(y·z)|z|² over ordered triples, obtaining 1, and 3 for the four-point witness. With the M:125 normalisation the values are −18,432 and −55,296. The triangle lies in the plane x+z=1, whose reflection fixes it. Centring brings the plane through the origin. Theorem 6 uses centred coordinates for intrinsic chirality. Theorem 10(a) permits the fixed-origin value on this achiral triangle.

### Independent quartic and literature check

I inspected [Harris, Kamien and Lubensky, arXiv v2, pp. 5–7](https://arxiv.org/pdf/cond-mat/9901174v2#page=5). Equation 8 and the following text identify the vector triple product. Equations 10–13 give the 234 contraction and four-point family. Equations 14–16 give the twelve coordinates, the 346 coupling and the printed coefficient −4 on each mixed quartic monomial. Equation 17 gives the distinct-rank construction, 18 uses two rank-2 tensors with a rank-3 tensor, and 25 supplies 122. The attribution and N0/N1_prov division are supported. I assessed the stated attribution, without making a priority claim.

For an independent computation I generated the twelve cyclic, even-sign images directly. I used no submission code or certificate values. My Cartesian tensors A, B, C of ranks 3, 4, 6 were the symmetric coefficient tensors of the following polynomials summed over points x. Write h=x·y and t=|x|²|y|², with y an auxiliary vector.

- A comes from 5h³ − 3th.
- B comes from 35h⁴ − 30th² + 3t².
- C comes from 231h⁶ − 315th⁴ + 105t²h² − 5t³.

I divided monomial coefficients by the respective multinomial multiplicities and checked every trace was zero. I evaluated J = εᵢⱼₖ Aᵢᵣₛ Bⱼₜᵤᵥ Cₖᵣₛₜᵤᵥ by summing all indices with ε₁₂₃=1. This is an odd SO(3) contraction in the one-dimensional 346 coupling space. It determines the factor up to a fixed scale.

| (a,b,c) | abc V | U | P | J | J/(abc V) | U − 3P | U − 4P |
|---|---:|---:|---:|---:|---:|---:|---:|
| (1,2,3) | 720 | 98 | 49 | 1,642,975,488,000 | 2,281,910,400 | −49 | −98 |
| (1,2,4) | 4,320 | 273 | 84 | −4,224,794,112,000 | −977,961,600 | 21 | −63 |

Dividing the measured column J/(abc V) by U − 3P gives **−46,569,600** twice. The determinant (−49)(−63) − 21(−98) = **5,145** excludes any common rescaling of the printed factor. The same Cartesian scale held at (2,3,5) and (1,3,4). Independently, Δ(U − rP) = (12 − 4r)(a²+b²+c²), forcing r=3 for a nonzero harmonic factor.

I also evaluated the binary forms at (1,t) by binomial expansion and interpolated their coefficients over the rationals. For exponents i,j of t in ranks 3,4 the first bracket contributes 6j−8i. A term of degree k=i+j−1 then pairs with degree 12−k of rank 6 with multiplier (−1)^k 12! k! (12−k)!. This second calculation gave the following exact I_346 values in the manuscript convention.

| Cloud | I_346 |
|---|---:|
| (1,2,3) | −28646805215170599793459200000 |
| (1,2,4) | 73663213410438685183180800000 |

Both give I_346/[abc V (U − 3P)] = 811984274806422896640000, twice C3 in M:153.

### General disc argument and finite controls

Counting incidences gives 3T=2E−3. Euler gives E=F+T+2. Therefore T=2F+1. The proper colouring gives exactly one boundary edge avoiding each colour, so there are (T+1)/2=F+1 retained edges. No orientation choice enters over F2. A path between triangle interiors can be moved off vertices and across edges in the interior of the disc, proving dual connectivity without an induction assumption.

For a relation on interior stars, extend its coefficients by zero on the rim. At an adjacent triangle the shared two coefficients stay fixed, and the zero triangle sums force the third to agree. For each colour a triangle touches its outer vertex, so all three propagated coefficients vanish. No single triangle needs to contain all outer vertices. Even alternating interior links and two-triangle overlaps give commuting checks. Hence the source has dimension T−2F=1.

In the retained graph, adjacent triangles give the same edge or two edges sharing an endpoint. Restoring both outer endpoints gives connectivity, so the interior incidence rows are independent. For the other boundary map, coefficients on opposite colour-c vertices agree across a retained edge, and a shared colour-c vertex already identifies the coefficients across any other interior edge. The coefficient at the deleted outer vertex is zero. These two ranks sum to F. The chain map sends a colour-c star to its link and cancels each other interior star in pairs. All triangles project to the one outer edge, whose endpoints are deleted. The all-edges cochain annihilates every interior link and evaluates to one there. This proves an isomorphism. At F=0 both chain spaces in degree one have a single generator, both sets of interior checks are empty and the same pairing works.

I reconstructed the triangles from C:138–140,147–149 and checked incidence, links, rim and connectivity. I searched cochains by increasing support, requiring even intersection with every link and evaluation one on the outer edge. This tests precisely the nonzero cohomology class by the preceding argument.

| d | (vertices, edges, triangles) | Retained edges per colour | Minimum cycle | Minimum cocycle | Minimum cocycles per colour |
|---|---|---:|---:|---:|---:|
| 3 | (6,12,7) | 4 | 1 | 2 | 3 |
| 5 | (12,30,19) | 10 | 1 | 3 | 8 |
| 7 | (21,57,37) | 19 | 1 | 4 | 20 |

All three colours agreed at each distance. I ran the four V:2236–2246 controls directly. The seven-vertex closed torus has 21 edges, 14 triangles and Euler characteristic zero. Adding it gives (13,33,21), unchanged triangular rim and Euler characteristic one, but two components. It failed connectivity. Removing a triangle failed the rim test, repetition failed uniqueness and identifying one torus vertex with the disc failed dual connectivity before the link test. The torus need not be three-colourable for this topology-only test. The cocycle formula remains finite in scope.

### Regression checks and conventions

- I checked Laplacians and the coefficient identity DᵀGD=|q|^(4l)G for every submitted integral matrix through l=4, taking G from the Fischer Gram matrix of K in C:87–99. Applying half the four-dimensional Laplacian gives the Jacobian constants 0,12,40,84,144. I reconstructed all 65 coupling row Gram matrices in C:2–68 and counted 12 square norms.
- With E=1+h² and σ the side sign, the sine numerator is 2σh and the cosine numerator is 1−h². Clearing E² in −d(cos θ)/dh gives 4h, so θ′=2σ/E off zero. The right and left limits are 2 and −2. The Padé denominator derivatives are −4/5 and −4/3+16u/21. Even the latter's maximum is −16/21 at 3/4. The minima of the denominators there are 2/5 and 3/14. Quaternion conjugation of the three coordinate axes gave common denominators 1,25,25,49,81,81,25.
- V:2502–2505 compares canonically reserialised parsed data. R:263–266 compares the raw certificate to emitted bytes. These checks and the manifest serve different purposes.
- I checked both joint-kernel rank identities independently for the seven codes in C:138–144. The X-only enumeration convention gives 16,384 and 2,048 equal-syndrome pairs at d=3, and 8,192 and 1,024 cycles at d=5. In the toric control the XOR of all nine H_X rows is zero, so the zero boundary has distinct witnesses. The XOR of the two L_X rows is 238608 with zero syndrome and L_Z pairings (1,1), giving two obstructions. This confirms the distinction in Theorem 12 between certificate type and witness.

## 3. Residual findings and regressions

**P0 — None.** The P1 and P2 counts below count each underlying issue once. The available snapshot does not establish when each issue arose.

### 1. P1 — A fresh seal can certify contradictory formula text

**Residual P1-2.** V:2543–2557 templates only 8 of the 17 manuscript overview rows. The entire report theorem table is templated at V:2626–2642, but V:2645–2652 covers S:45 and omits the standalone quartic correction in S:66. M:18 also has an unbound computational cutoff. The number pool at V:2527–2533 cannot distinguish these small integers.

I changed M:18 from l ≤ 4 to l ≤ 5 and reversed U − 3P and U − 4P in S:66. Each edit alone failed only `reviewed_text`. Updating just its section pin let each pass the text checks in isolation. By contrast, the same pin refresh did not rescue false changes at S:45 or M:179. In a clean temporary copy with both edits and only the corresponding two digest constants refreshed at V:2705,2712, I ran `python3 -I -B run_r4.py --write --jobs 2`. It exited 0 with **R4 WRITE PASS**, all 190 rejections and all 13 refusals. Both seals were created and all seven checksums passed. No template, expected count, guard or mathematical routine changed.

This is a coverage gap during an ordinary digest refresh. The original seals catch an unapproved byte edit. The supplied texts give the correct coefficient. To close the gap, render the complete M:13–29 overview, derive its cutoff from the checked couplings, and template S:66 using both quartic facts. Include both edits in tests that require failure at `theorem_statements` before digest comparison.

### 2. P2 — The manuscript summary drops the odd-sum hypothesis

**Residual P2-2.** M:20 and V:2550 state the repeated-degree vanishing rule without the odd-sum hypothesis present at M:131 and S:15. The single-shell cloud {±e₃} on channel zero gives M₂=8u²v². Its second self-transvectant is −1536u²v², so I_222=−1,179,648. This even triple contradicts the unrestricted summary. Add “odd” to M:20 and the matching template. Theorem 7 itself is correct.

### 3. P2 — Filesystem errors bypass the failure contract

**Residual P2-4.** A wrong Jacobian produced `BASELINE_FAIL` at `p1_jacobian` with zero perturbations, before tracing. In a separate late-failure test I made only the optimised mutation child return non-JSON with exit 0. R:217–237 rejected the output, retained diagnostics for all three modes and wrote `R4_FAILURE.json`. Both tests preserved the original seals, including their inodes and modification times.

Two direct counterexamples remain to R:17–20.

- In a writable copy missing M, R:198 raised `FileNotFoundError` before R:388–392. Exit 1 left the seals intact but produced no failure JSON.
- In another copy I appended one blank line to the runner to make new seal contents distinguishable and placed a directory at the failure-file path. After the tests passed, R:385 replaced both seals, then R:386 raised `IsADirectoryError`. The command exited 1 with **both seal hashes changed**.

R:316–338 stages both files and uses separate atomic replacements with attempted rollback on a move error. This gives per-file atomicity. The later cleanup lies outside rollback. Check that the diagnostic path is usable before committing, handle input and staging errors at the top level, and keep cleanup within the failure handling. Write structured diagnostics whenever the path permits and report a clear fallback otherwise.

### 4. P2 — Theorem 8 gives generic orbit sizes for all real parameters

**Additional precision finding.** M:116,139 defines clouds as sets and T as a union. M:149–153 quantifies over all real parameters while labelling the three families as 4, 6 and 12 points. O(1,0,0) has two distinct points, the axial extension of O(1,2,3) at d=0 has five, and T(1,1,1) has four. V:772–777,1775–1791 uses lists with multiplicity, while V:1604–1618,2597–2599 takes the displayed counts from the distinct fixed examples. Specify “generically” for the cardinalities or state the multiplicity convention for the polynomial identities. This leaves the audited numerical clouds and quartic correction unchanged.

**Other regressions found — None.**
