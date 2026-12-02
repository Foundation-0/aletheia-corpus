All 15 files read in full. Static audit complete — no shell execution was used (read-only scope per harness policy).

# Round-3 Blinded Static Audit Report — KahlerSchurPTKrein bundle

**Scope note:** This audit is strictly read-only static review. `lake build`, `VerifyAxioms.lean` execution, `python3 -I` runs, and the AST mutation suite were NOT executed here (harness policy); per instructions this is recorded as scope, not as a bundle defect. All findings below are from direct file inspection.

## VERDICT: **PASS**

## SEVERITY_COUNTS: Critical 0 / High 0 / Medium 0 / Low 0

## Findings

None. Criterion-by-criterion evidence:

1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity — PASS**
   - Zero occurrences of `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler` in code; zero Mathlib/Lean/Std imports (only `KahlerSchurPTKrein.*` project imports). `decide` is used (e.g. `KahlerSchur.lean:781`, `CholeskyDD.lean:735`) — permitted, not `native_decide`. `lean-toolchain` pins `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []` (pure Init).
   - `VerifyAxioms.lean` contains exactly 266 `#print axioms` targets, hand-counted per section: 131 GaussInt + 19 KahlerSchur + 81 SingularAssociator + 21 CholeskyDD + 14 PTKrein = 266, matching `EXPECTED_PUBLIC_THEOREMS = 266` (`verify_kahler_schur_ptkrein.py`) with enforced exact set equality. All four named theorems present: `ratqi_singular_schur_associator_closed_form` (VerifyAxioms.lean:261), `ep2_hamiltonian_defective` (:287), `parityEta2_involutive_hermitian` (:277), `nonvacuity_scaled_ldlt_2x2` (:274).
   - Prior findings closed: `IsHermIntPSD` scoped to ℤ[i]ⁿ vectors with explicit non-extension docstring (`GaussInt.lean:378-382`); `cleared_ldlt_psd_sound` — module header states no Bareiss elimination is formalized (`CholeskyDD.lean:7-9`); `ptkrein_schur_preserves_intertwining` docstring explicitly disclaims functor claims (`PTKrein.lean:283-289`); `octahedron_bargmann_product` cites Bargmann 1964 with no-Chern-number scope note (`KahlerSchur.lean:753-758`); `checkCholeskyDD` takes arbitrary `D` with `0 ≤ D k` gate (`CholeskyDD.lean:308-314`); unused hypotheses removed — `ep2_metric_dark_mode_noncongruence(kappa)` has no `_hk`, `ptkrein_schur_preserves_intertwining` has only `hInvR`, `herm_schur_congruence_cleared` has no `hD`, `kahler_dark_mode_split_bound` derives Hermiticity from `hBlockPSD.1`, `cholesky_dd_psd_sound` derives `0 < d` from the Boolean check.

2. **Mathematical Exactness & Law-4 Prior-Art Honesty — PASS**
   - `ep2_hamiltonian_defective` proves `H² = 0 ∧ H ≠ 0` (`PTKrein.lean:540-552`). Scaled LDLᵀ soundness, singular associator closed form, Krein laws all present and consistently stated over ℤ[i]/Q(i).
   - `ATTRIBUTION.md` cites Bargmann (1964), Provost–Vallee (1980), Albert (1969), Ostrowski, Crabtree–Haynsworth (1969), Carlson–Haynsworth–Markham (1974), Anderson–Trapp (1975), Yongge Tian (2004–2010), Mostafazadeh (2002), Bognár (1974), Bareiss (1968, background only). `VERIFICATION_RECEIPT.md` §3 tags every component `N0`/`N1` with the explicit statement "No component is claimed as `N2`"; in-code docstrings repeat `N1, not N2` (`SingularAssociator.lean` witness docstring). Zero N2 overclaiming.

3. **Python Verifier & R5 Suite — PASS**
   - Exact `Fraction`/QI arithmetic only; the single float is the disclosed refusal probe `FLOAT_PROBE = float(1)` (`test_kahler_schur_ptkrein_r5.py:29`), passed only to guards that must reject it. Zero bare `assert` in both files. `check_int`/`check_gauss_int` fail closed on `bool`/`float`/`Fraction`/non-integer-QI across all `Z`/`M`/`L`/`D`/`d` inputs; `rational_ldlt_cleared_int` refuses non-square (`LDLT_NOT_SQUARE`) and asymmetric (`LDLT_NOT_SYMMETRIC`) input. Every `ok_*` call in the verifier is the direct argument of `require(...)`/`require(not ...)`.
   - R5 controls use genuine non-PSD witnesses (`x^T Z x = -2`, `x* M x = -2`) and real range-violating associator input (`verify_kahler_schur_ptkrein.py` §7). Hardened nested-comment/string lexer with fail-closed unterminated constructs, expanded forbidden-token regexes, full 15-file hygiene scan, pinned exact Part A(2) counts (`A2_EXPECTED_COUNTS`), runtime benchmarks labeled `runtime_benchmark_us_not_a_proof`, and ordered `GATE_MANIFEST` gate-injection tests (15/10/9/23/15 sites) all present in `test_kahler_schur_ptkrein_r5.py`.

4. **Public Hygiene & Licensing — PASS**
   - No literal `/home/`, `/Users/`, `/root/`, or `$HOME` anywhere (the detectors assemble patterns from split strings precisely to avoid literals). No internal tracking IDs, tool names, or model/vendor names in filenames or prose. Clean MIT `LICENSE`; accurate `ATTRIBUTION.md`. `SPDX-License-Identifier: MIT` present in the first lines of all `.lean`, `.py`, `.toml`, `.md` files; `LICENSE`, `lean-toolchain`, `lake-manifest.json` exemptions documented in `ATTRIBUTION.md`.

## PROMOTE_TO_F0_AND_UPSTREAM: **YES**
