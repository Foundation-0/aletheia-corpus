# Round-2 Blinded Audit Report — S249 PiDichotomy (Peer B)

- **Target:** `track-s249-pi-packing-covering-dichotomy/` (clean snapshot `s249_r2_audit`)
- **Date (UTC):** `2026-12-01`
- **Audit Mode:** Independent blinded read-only CLI inspection (static full read of all 16 files; shell & write tools disabled)

---

VERDICT: PASS
SEVERITY_COUNTS: C=0, H=0, M=0, L=1
PROMOTE_TO_PUBLIC_RELEASE: YES

**[CRITICAL]**
None

**[HIGH]**
None

**[MEDIUM]**
None

**[LOW]**
- Documentation rationale imprecision in [PI_DICHOTOMY_RECEIPT.md](PI_DICHOTOMY_RECEIPT.md#L22): Class IV emptiness is attributed to packing angles of regular/root shells being π-rational, which is false for e.g. the tetrahedron (`t_pack=-2/3`, [tetrahedron_classIII](PiDichotomy/Polytopes.lean#L209)). The conclusion (no Class IV in the atlas) is nevertheless proved case-by-case by the classification theorems, so this is a wording fix only, e.g. "no treated configuration combines a packing defect with a rational covering angle."

**Verification Ledger**

- *Lean/algebra:* Read all five modules. [chebHom](PiDichotomy/ChebyshevObstruction.lean#L88) product/doubling/even identities, escape lemma, and coprime-denominator obstruction correctly yield [niven_rat_iff](PiDichotomy/ChebyshevObstruction.lean#L340) and [niven_sq_rat_iff](PiDichotomy/ChebyshevObstruction.lean#L376) (both directions, with explicit Chebyshev witnesses) and the unreduced-fraction traps `not_piRationalSq_of_not_dvd` / `not_piRationalSq_between_consec_ints`. `ZPhi`/`ZPhiSqrt2` norm multiplicativity and the coprime/non-unit obstructions, and the ordered `ZSqrt2` positivity closure (`pos_add`, `pos_mul` via Brahmagupta) supporting `not_piRationalZSqrt2_of_conj_gt_two`, `monicDeg2Witness_pi_defect`, `monicDeg4Witness_pi_defect`, are internally sound; spot-checked norms/minpolys (`icosaDodCovAlpha` N=80, `h4CovAlpha` N=1, `v600PackAlpha` N=-11, `v720CovRecip` N=151) match [PI_DICHOTOMY_RECEIPT.md](PI_DICHOTOMY_RECEIPT.md#L18).
- *Scope honesty:* The Niven `cos`-to-Chebyshev bridge, the S1 specification nature of [IsRationalPiAngle](PiDichotomy/Polytopes.lean#L53) (with N=3,4,6 Chebyshev cross-check), closed-form `A_n`/`D_n` Cartan inverses as specification (Lean proves node minimality and the divisibility dichotomies [A_n_min_tcov_sq_le_node](PiDichotomy/RootSystems.lean#L120), [D_n_min_tcov_sq_le_node](PiDichotomy/RootSystems.lean#L266)), kernel-checked E6/E7/E8 scaled inverses and node minima including E8 unique deep minimum vs shallow `9/4`, the Coxeter fundamental-domain input for V720, and the explicitly conditional [leech_conditional_spherical_pi_defect](PiDichotomy/LeechDecoupling.lean#L399) (design moment identity, facet rationality, Type-3 bound as hypotheses) are all disclosed consistently in source headers, [README.md](README.md#L16), and the receipt §3. No overclaim found beyond the LOW item.
- *Formal integrity (static):* [lean-toolchain](lean-toolchain#L1) pins `v4.36.0`; [lake-manifest.json](lake-manifest.json#L3) has `"packages": []`; all imports are intra-project. Full-text search found `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`set_option`/`Classical` only in comments, `#print axioms` lines, and the Python scanner's token list — none in Lean code. [VerifyAxioms.lean](VerifyAxioms.lean#L12) lists 116+40+31+14+2 = 203 theorems matching the module counts and receipt histogram (63+27+113=203, all within `[propext, Quot.sound]`); per instructions, live `lake` re-execution was not penalized in this read-only session.
- *Python rigor:* [verify_pi_dichotomy.py](verify_pi_dichotomy.py#L67) uses only `int`/`Fraction`/`Q5`/`Q25`/`ZSqrt2`/`Z[phi]` arithmetic with exact sign tests; the sole `math` use is `math.gcd`. `audit_self_ast` enforces zero `ast.Assert`, zero float literals/`float()` calls, zero `ast.Div`. Geometry is derived, not hardcoded: gift-wrapping [hull_facets](verify_pi_dichotomy.py#L372) with supporting-hyperplane checks and ridge-pairing completeness (600 facets of V120, 120 of V600 derived as facet-centroid duals), H4 chamber Coxeter/reflection checks plus vertex/bisector polar optimization for V720, exact Gauss–Jordan Cartan inversion (n≤20, closed forms to 40) and explicit E6/E7/E8 root/hole enumeration, and full 196,560-vector Leech shell histograms from the Golay construction with Type-3/deep-hole maxima (552/46 active). All 10 negative controls in `negative_controls` route through production validators (`verify_ade_classification_claim`, `verify_zphi_norm_obstruction`, `eval_leech_design_cert`, `parse_and_validate_axiom_output`, etc.).
- *Tests:* [test_pi_dichotomy_r5.py](test_pi_dichotomy_r5.py#L51) exercises boundary and failure paths thoroughly — zero denominators/inverses, degenerate/collinear hulls, ridge mispairing, off-sphere and origin-facet polytopes, V720 winner/minpoly/norm perturbations, singular Cartan matrices, wrong marks, Leech design-strength boundary (degree 10 passes, next fails; certificate length 6 vs 7; trap endpoints 1 and 3/2), Lean comment/string lexing edge cases, and mocked live-audit failures — using `TestFailure` rather than bare asserts, with self-AST hygiene.
- *Hygiene:* [LICENSE](LICENSE#L1) is standard MIT matching per-file SPDX headers; [ATTRIBUTION.md](ATTRIBUTION.md#L7) honestly credits Niven/Lehmer/Kronecker, Coxeter, Conway–Sloane/Parker, Delsarte, Fazekas–Levenshtein, Bannai, and Dutour Sikirić–Schürmann–Vallentin. Module/theorem counts and the 15-file checksum manifest are internally consistent; no host paths or workflow jargon found in sources or docs.
