VERDICT: PASS_WITH_FIXES | P0:0 | P1:1 | P2:6

No mathematical error was found. The one P1 is attribution: the core of Theorem D is a published theorem that the bundle neither cites nor separates from its proposed contribution.

## 1. Summary

| Area | Result | Basis |
|---|---|---|
| Integrity / R4 | PASS | Manifest 8/8, clean replay exact, all single-point faults refused. Limits of the evidence in P2-2, P2-3, P2-4 |
| Axis A | PASS | Proof checked, general connecting map and scalar loss tested by independent lattice code. One wording fix (P2-1) |
| Axis B, continuous | PASS | Proof checked. Determinants, full decoder and rank 29 / 19 recomputed. No hidden rank deficiency found for h != 0 |
| Axis B, integral | PASS | All counts recomputed. Facet count confirmed by symmetry, rank check and two smaller exhaustive hulls |
| Axis C | PASS | Both signatures, minimality of 8 and the whole averaging / margin-630 chain confirmed |
| Axis D | PASS (mathematics) | Kernel dimension matches exactly in 63 (S, width) cases. No missing factor, edge exception or non-symmetric leakage |
| Novelty / Scope / Cleanliness | PASS_WITH_FIXES | Scope is honest and the files are clean. Theorem D prior art missing (P1-1), sources not traceable (P2-5) |

## 2. Independent recomputation receipt

My scripts were written from the definitions. They import nothing from the bundle and read no certificate values. All arithmetic is exact and CPU-only.

**Integrity and replay**
- `sha256sum -c`: 8/8 OK. `run_r4.py --check --jobs 2` on a copy: exit 0, 62 fields, 98/98 killed, 3 modes with byte parity, 0 survivors / misattributed / exception-only, `AST-folded=PASS`, `PYCACHE=0`. The copy stayed byte-identical to the snapshot.
- Own AST scan of the four scripts: 0 `assert`, 0 true division, 0 float/complex constants or calls, no `eval`/`exec`.
- `independent_checks.py` neither imports nor reads the primary script. It opens the certificate only in its non-emit comparison. The only substantial code lines shared with the primary are 3 lines of command-line handling. Its algorithms differ (exterior-algebra minors, Cayley-Dickson doubling, explicit adjoints, permutation enumeration, elimination). Some of the 62 fields are nevertheless inputs or formulas rather than derivations: see P2-2.

**Fresh-write probes** (`run_r4.py --write --jobs 2`, each on its own copy)

| Edit | Exit | Bundle |
|---|---|---|
| Eigenvalue formula in `verify_langlands_hg.py` | 1, `FAIL document MANUSCRIPT.md` | unchanged |
| `345600` -> `345601` in `MANUSCRIPT.md` | 1, `FAIL document MANUSCRIPT.md` | unchanged |
| Minimal dimension 8 -> 4 in `STUDY_REPORT.md` | 1, `FAIL document STUDY_REPORT.md` | unchanged |
| Same margin fault in both implementations | 1, `FAIL document MANUSCRIPT.md` | unchanged |
| False sentence in manuscript and embedded template | 1, `FAIL document MANUSCRIPT.md` | unchanged |
| The same, plus the pinned digest | **0, sealed** | rewritten with a false sentence (P2-3) |

**Axis A**
- Connecting map: image length = I_T(n)+I_V(n)-I_E(n) in 360 random cases (ranks 1-3, general T, V, D). Scalar loss I_T(r)-I_T(min(r,v(t))) in 1680 cases, including t=0.
- Commutator reading: checked by hand that f T^-1(-Du) is well defined modulo R exactly when f lies in the p^n-torsion.
- Types (1,1) vs (0,2). Tips for ratios 1/9 and 2/9 coincide, with 3 vertices each. Coupled types (0,3,3) vs (0,2,4). No unit dependence at diagonal depth 0 or 1 in the tested grid, in agreement with the written minimality argument.
- A, B, BA, A^2 = (0,1,2), (0,1,2), (2,2,2), (0,2,4). Profiles (3,6,6,6) vs (2,4,5,6). Tensor type (0^4,1^6,2^2), profile (8,10,10,10). The general evaluation formula was also checked at order nine: (0^6,1^2,2).
- Qualifications are present and adequate: specified marking, scalar identification, single apartment, no archimedean height.

**Axis B, continuous**
- D = -2 phi on all 343 imaginary basis triples, with D obtained by finite differences of N alone.
- Compact metric definite. Split metric has three hyperbolic pairs and a negative middle line, inertia (3,4).
- 240 signed forms, 30 supports, 15 queries giving 240 distinct words, 3 hits per support, lower bound 15.
- det L = -512 h^3 and det H = -8192 h^3 at 40 random regular pairs, including u != 0 and unordered diagonals. Calibration values (-4096, -65536).
- **29 / 19:** a decoder using only the 29 readings recovered the pair, the complex part, the Gram matrix and Re det at 12 random charts with non-unit Gram. Lifts with equal Gram and equal Re det gave identical 84-entry tables. The exact Jacobian has rank 29 for the 29 readings, 29 for all 84 entries, and 19 with the pair fixed. The written invariance-of-domain argument supplies necessity.
- **Boundary:** on each of the six walls a1=a2, a2=a3, a1=a3, s=0, t=0, v=0, a sample gave rank 6 for both 9x9 systems. The exclusion h != 0 is therefore needed for this protocol and the text states it.

**Axis B, integral**
- All seven exchanged codes give 240 units closed under multiplication. The unexchanged code fails closure, so the exchange step is essential.
- Units 16 / 240, rays 51 / 723. Separating subsets of sizes 1-4: 0, 0, 0, 140. Subsets detecting enlargement, sizes 1-3: 0, 0, 7. Listed words all correct.
- Facets: 3*2^16 = 196,608. Sampled walls in each of the three families are valid on all 51 rays, with incident rank 26; slot sign changes carry one wall to all others in its family. Exhaustive enumeration of the analogous hulls with 1 and 2 slot coordinates gives 12 and 48 = 3*2^(2n). The full 196,608 were not enumerated.
- Mixed Cartan gcd 345,600.

**Axis C**
- Quaternion associativity, both turns, commutation with F, trace determinant -1 and anchor determinant -1 confirmed. Forms on two blocks are alternating, unimodular, F-invariant, J-symplectic and K-antisymplectic, with inertias (8,0) and (4,4).
- **Minimality:** the two turns make the space a quaternion module, so its real dimension is a multiple of 4 and 6 is impossible. In dimension 4 the invariant symmetric forms are one-dimensional, so the form is definite up to sign. 8 is minimal. With J alone the dimension-4 invariant space is four-dimensional, which matches the text's remark that dropping K changes the answer.
- (7,30,75): counts (177705, 921510, 116235), total C(75,4). Kernel entries (62208/69629, -1626966/134334235, 2191428/6582377515). Eigenvalues (1620/18033911, 433350/45395707, 208360944/226978535), all positive. Raw diagonal zero.
- The primitive projection formula was checked against a direct projection in dimension 4. The 45-vertex subset, trace 315, operator inequalities, congruences and margin 630 were re-derived.

**Axis D**
- For S = {}, {2}, {3}, {4}, {5}, {2,3}, {2,4}, {3,4}, {2,3,4} and seven widths each, the nullity is 0 below w = 4+sum(s+1) and exactly (d-w+1)(d-w+2)/2 from w on. This equals the space of symmetric multiples of the stated generator.
- The proof is sound: distinct primes, an antisymmetric quotient forcing the second (y-x), and primitive factors giving integrality.
- Four nested experiments: widths (2,3,4,7), nullity 1 each, minimum ranks (3,4,8,12), slope-two one-norm 12, depths (0,2,2,0,0,5). The printed signed table matches.

**Cleanup:** `/tmp/review_filtered_ops` deleted (`test ! -e` succeeds). The snapshot is unmodified and contains no bytecode.

## 3. Findings

### P0

None

### P1

**P1-1. The kernel and sharp-width core of Theorem D is published and uncited.** `MANUSCRIPT.md:194`, `STUDY_REPORT.md:38`

L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), Theorem 1, states the following. For line sums in finitely many directions on a rectangular grid, every integer function with zero sums is uniquely a combination of shifts of one product of binomials. Such functions are nonzero only once the grid exceeds the sums of |a_d| and |b_d|. Remark 1 there allows integer coefficients. Margins, position, weight and slopes are the directions (1,0), (0,1), (1,1), (1,-1), (s,1), (1,s). I read the statement in the authors' PDF at https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf.

What remains beyond that theorem is the extra (y-x) forced by symmetry (one width unit), the symmetric threshold rank, and the replacement of readings by tensor-calibrated losses. The bundle marks all of Theorem D `N1_prov`. Its N0 list credits only "projection by Laurent substitution", and its stated search for "the joint projection kernel" did not report this result. The disclaimer of worldwide priority reduces the problem but does not tell a reader that the main algebra is known.

*Repair:* cite the paper in Section 6 and in the novelty section. Mark the kernel ideal and width mechanism for unrestricted tables N0. Limit `N1_prov` to the symmetric refinement, its rank and the calibration step. Update the embedded text and digests, then reseal.

### P2

**P2-1. "Diagonal matrix units" is too weak.** `MANUSCRIPT.md:49`. When a diagonal block has size above one, diagonal units alone do not show that the block vanishes. The conclusion is correct. *Repair:* say "matrix units inside the diagonal blocks".

**P2-2. Several of the 62 "arithmetic" fields are not computed results.** `verify_langlands_hg.py:208`, `verify_langlands_hg.py:282`, `independent_checks.py:231`, `independent_checks.py:299`. `minimum` is the length of a hard-coded list, yet it fills the "exactly 29 ... necessary" sentence. `facets` is the formula 3*2^16 in one script and a count of 2^16 tuples in the other. `keep`, `linear`, `quad`, `asks`, `tests` and `parameters` are essentially inputs. Agreement between the scripts is not evidence for these. *Repair:* label them as inputs or proof-backed constants in the report, or add an exact rank-29 Jacobian test and a representative facet-rank test.

**P2-3. A coordinated prose edit can be sealed.** `STUDY_REPORT.md:44`, `independent_checks.py:448`. Changing "Four suffice" to "Five suffice" in the manuscript, the embedded template and the pinned digest gave exit 0 and a valid new seal, although the certificate still shows 140 working four-subsets. The report's claim that write mode cannot reset the baselines is literally true, and the report says general statements rest on the proofs. *Repair:* state that the digests detect uncoordinated edits only, and publish the manifest digest outside the bundle.

**P2-4. The 98/98 mutation score overstates sensitivity.** `mutate_langlands_hg.py:88-96`, `mutate_langlands_hg.py:120`. 62 mutants alter one JSON value and check that unequal bytes differ, and 24 are prose edits caught by byte comparison. Only 12 mutate mathematical code. The zero values for survivors, misattribution and exception-only are literals, though any violation does abort the run. *Repair:* report the 62 / 24 / 12 split beside the total in the report, and derive the zero counters from observed outcomes.

**P2-5. Sources cannot be traced by an outside reader.** `STUDY_REPORT.md:36`, `MANUSCRIPT.md:11`. There is no bibliography. N0 material is credited to unnamed local reports, a "sealed study" and an "earlier frontier synthesis" that are not in the bundle, so I could not verify those attributions or the statement that their manifests were checked. *Repair:* add a reference list with standard sources for the seven maximal octonion orders, the Albert cubic, the determinant (Lorentzian) form and equiangular-line methods, and identify the internal inputs by title and digest.

**P2-6. `--check` does not run in a read-only directory.** `mutate_langlands_hg.py:104`, `STUDY_REPORT.md:46`. It creates temporary folders in the working directory and fails with `Permission denied`, which looks like a verification failure. *Repair:* use the system temporary directory for mutants, or document that a writable copy is required.

**Checked with no finding:** no global shtuka construction, adelic existence or global height is claimed. Finite computations are separated from written general proofs. No personal paths, addresses, URLs, tracking codes or unexpected files were found, including in folded string expressions.
