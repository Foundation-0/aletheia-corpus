# S241 Stage-1 Report: Pure-Q Taylor-Tower Exact AD & Schur Certificate Engine

Verdict: **PASS** (see `STAGE1_VERDICT.json`, re-derived by `verify_s241_eshkol_taylor_ad.py --check`).
Every number below is taken from `STAGE1_VERDICT.json` and reproducible via `--check`.

## What was built

- Lean 4.36.0 pure-Init formalization under `lean/`: 57 comparator theorems (TaylorRing ring laws + Cauchy coefficients, RecipPow cleared reciprocal uniqueness + power rule, GuwHessian series-evaluated quadratic coefficients (`quad_eval_c0/c1/c2`) + polarization from series, SchurInertia SOS/PSD/obstruction + Hessian-Schur bridges, EpochRegion never-issued anti-confusion), each of the 12 `lean/` files SHA-256-hashed in the verdict and each exported theorem statement pinned verbatim in `lean/comparator.json` (`theorem_statements_pinned = 57`), plus 6 Challenge-spec bridges in `VerifyAxioms.lean` (one positive `nonvacuity_*` witness theorem per module, inside the comparator list). Isolated tempfile `lake build` RC=0, 0 warnings; the #print-axioms name set equals exactly the comparator+bridge set (63 lines), every axiom within `[propext, Quot.sound]` (zero `Classical.choice`, zero `sorry`, zero Mathlib, zero `native_decide`, zero `ac_rfl`).
- `s241_taylor_ad_core.py`: exact `Fraction` truncated ring `Q[eps]/(eps^3)` (Cauchy mul, recip/div on every denominator with nonzero constant term, bounded non-negative pow), closed DAG evaluator (unknown/transcendental ops refused), GUW directional Hessian recovery by polarization, exact Bareiss determinant (dim <= 3, singular matrices return 0), full symmetric-2x2 PSD predicate (`a>=0, c>=0, det>=0`, including the singular-pivot boundary), PD and exact inertia `(n+, n-, n0)` certificates, and strict monotonic never-issued epoch combinator/lift/liveness (`epoch_fresh(issued_epochs, next_epoch)`; popped epochs stay issued forever).
- `oracle_s241_independent.py`: zero-shared-code oracle (monomial expansion with formal partial derivatives for polynomial DAGs, naive 5-wide series product, Neumann-sum series quotient verified by re-multiplication, series evaluation for non-constant denominators, diagonal+determinant 2x2 PSD criterion, PSD-based inertia, max-based never-issued epoch check). Exact `Fraction ==` agreement with the core on every corpus gradient, Hessian, product, quotient and PSD verdict (5 DAG cases, 12 PSD-corpus matrices), and both refuse a zero constant term in division.
- `verify_s241_eshkol_taylor_ad.py`: fail-closed `--run`/`--check` with full-tree AST exactness audit of the trust path, isolated Lean build + live axiom audit, comparator statement-pin validation, and 49 domain-valid R5 must-fail probes checked against real verifiers with exact expected messages (real `0.1` float probes included).

## Witnesses (from STAGE1_VERDICT.json)

- mul witness series: `[[10, 1], [19, 1], [44, 1]]`; univariate rational series at 3: `[[4, 1], [-3, 1], [3, 1]]`.
- Bareiss det3 witness: `8`; singular Bareiss witness: `0`.
- epoch fresh witness: `6`; issue witness fresh `6`, issued-after `[1, 2, 4, 5, 6]`, next-after `7`.
- Schur PSD witness psd=`true`, bareiss pivot `8`, schur complement `2`.

## Verification evidence

- `verify_s241_eshkol_taylor_ad.py --check` re-derives this verdict byte-for-byte (including the Lean build and axiom audit).
- Unit tests in `test_s241_eshkol_taylor_ad.py` pass under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` (run them to see the count).
- `aletheia mutate` on `s241_taylor_ad_core.py` kills every mutant; `aletheia audit-check --safety-scan` passes (re-run both to reproduce; no counts are claimed here beyond the verdict).
- Workspace: 0 `.pyc`/`__pycache__`/`.lake/` in the track dir, 0 host-path strings in artifacts (repo-relative names only).

## SHA-256

- `PREREGISTRATION.json`: `a0fe8dc1ad74c5dfeeedc3ff9d335304518c9c4921e0c82300925dd908f161d8`
- `lean/S241.lean`: `adb3c11c676d1f20a532f92ceffa3db6a51923349b1adcd1fdbdcfd2ed6c67de`
- `lean/S241/Challenge.lean`: `28b0a018274aa10801ce571c83bd619dc697e28b9377d65e39482a143e581e01`
- `lean/S241/EpochRegion.lean`: `90db020ba3ae6c75418183892eb5613655b4f39e3ff94f022c920c94e2ebb569`
- `lean/S241/GuwHessian.lean`: `2e98ad26ffd838af66ad367fc7fad28ec5079b808853ac3fd075cf570362be75`
- `lean/S241/RecipPow.lean`: `11222546a4c4d7de441a69f6e907de7bf216d7568b42685bb24f670b604b9e26`
- `lean/S241/SchurInertia.lean`: `1fe7d0e58c303dee2b2ad54b5ebe8b87289e8238c78cce97e0bc410c45190886`
- `lean/S241/TaylorRing.lean`: `733e015c52caed8beb9183ce0696f4c6d20a5af0339535f3f2f3b1b5380c4bf2`
- `lean/VerifyAxioms.lean`: `eb6a720e1a42b32835ddd072db8737b0eb0e8e08b3f87c45f03ba30a6c480253`
- `lean/comparator.json`: `147a02e8edb8fe160698ecc6d72d9c3bce8b3e1fb1c9ff57d794d41f4ae2bafd`
- `lean/lake-manifest.json`: `e526739af1088e6c0b9e6fd184305c73164d0657be23b3457c5e90f18a43c68b`
- `lean/lakefile.toml`: `6f8d45b049615985ef50e026e02ea0df04a379214d48b35c04b00fa8af849ae5`
- `lean/lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `oracle_s241_independent.py`: `7aa0fba1f54519ea7e71a59ad8c057353efaf11dd140c4efe7fd060547187c30`
- `s241_taylor_ad_core.py`: `4d5f77a8cb721df58e46da98f58198ca69f194e649dec238651a0a1c270e5351`
- `test_s241_eshkol_taylor_ad.py`: `a68ff509a2bd7da54bbf7678faaf2c1b46257b3c724aba9cb5e1aa1f7dc55e39`
- `verify_s241_eshkol_taylor_ad.py`: `8d96e5d5ddb17fdfa83f72a06072c831b23a196c79a42641d4b96ca9a4218c78`
- `STAGE1_VERDICT.json`: `31c8fb224b3e79bce325c1e4d32f1fddf21a2b9caa38bac169f32fdbf089f231`
