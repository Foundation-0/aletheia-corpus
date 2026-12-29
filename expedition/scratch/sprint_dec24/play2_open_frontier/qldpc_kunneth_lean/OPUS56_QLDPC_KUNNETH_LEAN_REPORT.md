# QLDPC Kunneth Lean report

## STATUS: COMPLETE

- Package: Init-only Lean 4.37.1, no packages. 12 library modules (4,378 lines), plus AxiomAudit.lean (114 lines), 4,492 Lean lines total. 17 checksummed files plus SHA256SUMS (18 files). Audit: 12 modules, 1,066 constants, 564 theorems.
- Axioms: exact list `[propext, Quot.sound]` only. All 67 `#print axioms` targets show `propext` or `propext, Quot.sound`; no `sorryAx`, `Classical.choice` or `ofReduceBool`.

## Verification (guarded synchronous runs)

- deliverable: `lake build --wfail` RC=0, 18s; `lake env lean AxiomAudit.lean` RC=0, 1s (12 modules, 1,066 constants, 564 theorems, only propext and Quot.sound); `lake env leanchecker --fresh QldpcKunneth` RC=0, 55s.
- isolated copy (clean sources only): `lake build --wfail` RC=0, 533s; `AxiomAudit.lean` RC=0, 0s; `leanchecker --fresh QldpcKunneth` RC=0, 47s. All three returned RC=0.
- Params.lean: RC=0, 1s, wrote 34 certified values. Export.lean: RC=0, 0s, wrote 880 rows; `supp_shift` axioms `[propext]`, `supp_factor` `[propext, Quot.sound]`; only deprecation warnings in the work file.
- crosscheck.py: RC=0, 5s, 100% match with `math0#441` study data. p127 values `[1270,254,508,508]`; H_X and H_Z rows match; factor 6/8 match; w6 `[1344800,3200,670800,670800]`; w8 `[1344800,3362,670719,670719]`; direct elimination gb127 (113,113,28), gb63 (49,49,28), gb12 (10,10,4), gb7 (7,7,0), d3 k=8, w6 K=40, w8 K=41; `ok`.
- `verify_apros_gate.py --dupes --strict deliverable/README.md`: PASS, 0 failures, 0 warnings (0/0), RC=0.
- `sha256sum -c SHA256SUMS`: 17/17 OK, RC=0. `find deliverable` for `.lake`, `__pycache__`, `*.pyc`: 0 hits. `work/isolated_check` and `deliverable/.lake` removed.

## Unconditionally proved theorems

- Foundations: `Poly.quo_rem`, `Poly.bezout`, `Poly.dvd_gcd_iff`, `Poly.gcd_eq_of`, `Poly.deg_mul`, `Poly.hasDim_multiples`, `constant_term_of_dvd`; `Cyc.ofPoly_{mul,add,one,toPoly,eq_iff}`, `Cyc.star_X_mul_X`; `circ_{mul,add,eq_iff,transpose}`, `antipode_antipode`; `HasDim.unique`, `rank_spec`, `rank_nullity`, `rank_transpose`, `quotDim_of_dims`, `css_dimension`.
- Two-block cyclic law for every L >= 1, odd or even, repeated factors allowed: `hasDim_ker_circ`, `rank_circ`, `bicycle_orthogonal`, `image_bicycleX`, `rank_bicycleX`, `rank_bicycleZ`, `deg_common_antipode`, `bicycle_dimension` (`k = 2 deg gcd(a, b, t^L - 1)`), `bicycle_homology`.
- Lifted products over commutative rings with involution: `lifted_product_orthogonal`, `lifted_product_binary_orthogonal`, `lifted_product_dimension`, `lifted_product_dimension_cyclic`, `lifted_product_ranks_cyclic`.
- General SNF/diagonal Kunneth formula: `exists_diagonal`, `kernel_dimension_diagonal`, `lifted_product_dimension_diagonal` (`k = 2 * sum_{i,j} deg gcd(d_i, e_j, t^L - 1)`), `lifted_product_dimension_exists`.
- Layered cyclic case: `layered_product_dimension`, `two_K_law` (`k = 2K`).
- Refutation of general `k_LP = 2K`: `equal_kernels_zero_logical` (L=7, `1+t+t^3` and `1+t^2+t^3` both have K=3, code k=0); `diagonal_eight_logical` (L=3, `diag(1+t, 1+t)` has K=2, product with itself has k=8).
- Hypergraph products: `hypergraph_product_orthogonal`, `hypergraph_product_dimension` (`dim ker A * dim ker B^T + dim ker A^T * dim ker B`), `hypergraph_product_square`, `hypergraph_product_square_ranks`.
- Concrete instances: `bicycle_127`, `bicycle_127_ranks` (n=254, k=28, ranks 113/113); `bicycle_63`, `bicycle_63_ranks` (n=126, k=28, ranks 49/49); `bicycle_even`, `bicycle_12_ranks` (L=12, k=4, ranks 10/10); `factor_kernel` (w6 K=40, w8 K=41); `product_qubits` (n=1,344,800); `product_six` (k=3,200); `product_eight` (k=3,362); `product_ranks` (670,800 / 670,719); `lifted_factor` (k=80 / 82); `lifted_factor_ranks` (16,360 / 16,359); `rect_orthogonal`, `rank_rectX`, `rank_rectZ` (508/508), `rect_dimension` (P=127, n=1,270, k=254).
