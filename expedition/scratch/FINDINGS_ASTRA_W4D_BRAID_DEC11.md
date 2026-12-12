# Exact Hodge and five-point compatibility
Checkout `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4d-braid`
Branch `feat/hodge-borromean-cayley-menger-exact` off main `16fc64e2f8bbc75840cb278d42c3715d798fdfdc`
Local commit `03c8e2108ae2b126e6972989e0012aa4872ef014` with a clean working tree.
Inspected both remote heads, open issue 2 and PR 1. No common changed paths with the PR and merge-tree passed.
All additions live in `exact_complexes/`. CPU only, CUDA disabled, no pushes, remote changes or Lean/Lake builds.
Rational degree-k projectors split gradients, boundaries and harmonics. βk = dim Ck − rank Bk − rank B(k+1).
Minimum support is certified by column independence. Filling the tetrahedral shell changes β₂ from 1 to 0.
Triangle h=(1,−1,1) has pair β₁=(0,0,0), global β₁=1 and projector hhᵀ/3. Filling kills it.
Lock energies 12/25 → 21/25 for either key alone, 0 together. Odd holonomy survives filling.
Unsigned nullity equals the bipartite component count. A nonzero bipartite part imbalance costs one trace-free mode.
On Kₙ the trace-free signless eigenvalue n−2 separates zero and positive tetragonal shear.
K₅ minus 34 gives F=(dD−M)²−4HᵤHᵥ=−4d det G. Nine unit lengths give [0,8/3] in E⁴ and both closed exterior rays in (−+++).
Singular bases use radical couplings. One has F identically zero yet only D≥0 works in (−+++).
Pair length 6, triple side 8, cross length 5 give q=16, r=−16. All pair squares pass but −4096 ≠ 4096.
Within-group lengths 4 and cross length 3 give five strict tetrahedra, CM=16384 and inertia (3,1,0).
Sharp integer diameter 4. Through 3 all 1675 locally valid assignments of 59049 embed. Through 4 there are 2020 failures, 760 strict.
Python and independent checked C11 each accepted 77/77 and rejected 348/348 distinct mutants. ASan and UBSan clean.
3× isolated stdout byte-identical, also identical in a fourth optimized strict sanitized run. Zero bare assertions.
Suite stdout SHA256 `df54e8d9aecfcdf324bd0efc0c7880523bbbd7b683ca15e424bedfed521ae92d`
Peak measured child RSS 95124 KiB across runs, 94724 KiB on final replay, below 250 MiB.
`cd exact_complexes && ./check.sh` passed. `sha256sum -c SHA256SUMS` passed all 20 entries.
SHA256SUMS digest `ceeb2863b66367b67d3447fb33ac55d19edf4a3fbaf8c50f472adddf338d2492`
