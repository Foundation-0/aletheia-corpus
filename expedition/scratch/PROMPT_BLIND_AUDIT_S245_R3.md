Work strictly as ONE agent; NEVER invoke workflow/subagent tools, NEVER modify any files, and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-3 blinded static audit of a self-contained Lean 4.36.0 + exact-Q(i) Python verification bundle in the current working directory.
Note: Shell execution is intentionally disabled by harness policy for read-only isolation; independent execution gates (`lake build`, `VerifyAxioms.lean`, `3x -I`, AST mutation suite) run separately in the external harness. Record the read-only scope honestly as a scope note, and do NOT classify lack of shell access itself as a High/Medium bundle defect.

Read ALL 15 files in full using parallel read calls:
- `LICENSE`, `ATTRIBUTION.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `KahlerSchurPTKrein.lean`, `VerifyAxioms.lean`
- `KahlerSchurPTKrein/GaussInt.lean`, `KahlerSchurPTKrein/KahlerSchur.lean`, `KahlerSchurPTKrein/SingularAssociator.lean`, `KahlerSchurPTKrein/CholeskyDD.lean`, `KahlerSchurPTKrein/PTKrein.lean`
- `verify_kahler_schur_ptkrein.py`, `test_kahler_schur_ptkrein_r5.py`, `VERIFICATION_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Verify ZERO `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib imports in code.
   - Verify `VerifyAxioms.lean` covers ALL 266 non-private theorems (exact set equality against the 5 modules, including `ratqi_singular_schur_associator_closed_form`, `ep2_hamiltonian_defective`, `parityEta2_involutive_hermitian`, `nonvacuity_scaled_ldlt_2x2`).
   - Verify closure of prior naming/scope findings: `IsHermIntPSD` / integer-PSD scope, `cleared_ldlt_psd_sound` (no Bareiss claim), `ptkrein_schur_preserves_intertwining` (no functor claim), `octahedron_bargmann_product` (no uncited branding), generalized `checkCholeskyDD` with arbitrary non-negative `D`, and removal of unused/redundant hypotheses (`_hk`, `_hInvL`, `_hD`, duplicate `hG`/`hD`).
2. **Mathematical Exactness & Law-4 Prior-Art Honesty:**
   - Check `GaussInt`, `RatQI`, `KahlerSchur`, `SingularAssociator`, `CholeskyDD` (scaled `LDL^T`), `PTKrein` (including `ep2_hamiltonian_defective` `H^2 = 0, H != 0`).
   - Verify honest `N0`/`N1` tagging citing Bargmann (1964), Provost-Vallee (1980), Albert (1969), Ostrowski, Crabtree-Haynsworth (1969), Carlson-Haynsworth-Markham (1974), Anderson-Trapp (1975), Yongge Tian (2004-2010), Mostafazadeh (2002), Bognar (1974), Bareiss (1968), with zero `N2` overclaiming.
3. **Python Verifier & R5 Test Suite Rigor:**
   - Zero floats in arithmetic (single explicit float refusal probe allowed if disclosed); zero bare `assert`s; fail-closed `check_int`/`check_gauss_int` on all `Z`/`M`/`L`/`D`/`d` inputs and `rational_ldlt_cleared_int` (including exact symmetry refusal); every `ok_*` predicate called only directly inside `require(...)`.
   - Verify R5 negative controls genuinely test non-PSD witnesses (`x^T Z x < 0`, `x^* M x < 0`) and real range-violating associator inputs.
   - Verify hardened nested-comment/string Lean lexer, expanded forbidden-token checks, full-bundle hygiene scan, exact Part A(2) deterministic counts, runtime-benchmark labeling for Part B stress checks, and ordered `GATE_MANIFEST` gate-injection tests in `test_kahler_schur_ptkrein_r5.py`.
4. **Public Hygiene & Licensing:**
   - Verify ZERO raw unix home paths (`/home/`, `/Users/`, `/root/`), ZERO `$HOME` paths, ZERO internal tracking IDs (in filenames, split strings, or prose), ZERO internal tool names, ZERO model/vendor names, clean MIT `LICENSE`, accurate `ATTRIBUTION.md`, and `SPDX-License-Identifier: MIT` headers across `.lean`, `.py`, `.toml`, and `.md` files.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings (or explicit `None` if clean) with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
