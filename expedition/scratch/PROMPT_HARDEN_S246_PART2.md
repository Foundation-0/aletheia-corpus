The Lean modules in `Strike3/` and `VerifyAxioms.lean` are already updated and passing (`lake build` + `lake env lean VerifyAxioms.lean` -> 246/246 theorems `<= [propext, Quot.sound]`). Do NOT undo those Lean proof improvements; only add missing `-- SPDX-License-Identifier: MIT` / `# SPDX-License-Identifier: MIT` headers if missing on `Strike3/RatQ.lean`, `Strike3.lean`, and `lakefile.toml` (and re-run `lake build` + `lake env lean VerifyAxioms.lean` after).

Finish all remaining fixes from `../verification/reports/AUDIT-S246-R1-PEER-A.md` and `../verification/reports/AUDIT-S246-R1-PEER-B.md` in the current working directory (`track-s246-bruhat-tits-kjet-bregman`, pure math/FV only, zero ML/RL):

1. **Licensing & Attribution (Peer A H3, Peer B M2):**
   - Create standard MIT `LICENSE` (Copyright (c) 2026 The Strike3 authors).
   - Create `ATTRIBUTION.md` (with `<!-- SPDX-License-Identifier: MIT -->`), stating the SPDX coverage across `.lean`/`.py`/`.toml`/`.md` (`lake-manifest.json` and `lean-toolchain` covered by `LICENSE`), confirming zero third-party code copied, and listing ONLY real published mathematical references with authors & years/IDs: Gubser et al. (2017, arXiv:1605.01061), Kozyrev (2002), Bendikov-Grigor'yan-Pittet-Woess (2014), Zakharov (1968), Craig-Sulem (1993), Bernstein (1912), Amari-Nagaoka (2000), Nesterov-Nemirovski (1994). Do NOT cite `arXiv:2611.36584v1`, `3D-global.tex`, or unlinked repo slugs (`ultrametrica`, `atlas-lean`, `teorth/sendov`).

2. **Harden `verify_strike3.py` (Peer A H1, H2, H3, M1, M2, M4, Peer B M1):**
   - Add `# SPDX-License-Identifier: MIT` on line 2 (after `#!/usr/bin/env python3`).
   - Remove ALL internal tracking/methodology IDs from comments/docstrings/output/JSON: remove `"STRIKE-3"`, `"track-s246-..."`, `"R5"` (in prose/labels/JSON keys; e.g. use `must_fail_controls`), `"Law-4"`, `"E1-E6"`, `"arXiv:2611.36584v1"`, `"L2855"`. Zero `[REDACTED_SECRET:unix_home_path]` or `$HOME/...` or model/vendor/CLI names.
   - **H1 (Genuine computational must-fail controls — NO synthetic early input guards or straw-man helpers):**
     - Critical/supercritical pinch control (`ERR_CRITICAL_OR_SUPERCRITICAL_PINCH`): replace early `if rho >= Fraction(p): raise` with `certify_uniform_resistance_bound(p, rho, claimed_bound, max_depth)` that computes `schur_res(p, rho, L)` iteratively and fails when `r_L >= claimed_bound` (tested at `rho=p=2` and `rho=4>p=3` and a tight wrong subcritical bound).
     - Constant-1 3-wave inequality (`ERR_QUAD_RESONANCE_CONST1_VIOLATED`): unify with Lean's exact inequality `c * min(r1, r2) <= r1 + r2 - r3` in `certify_box_inequality(r1, r2, r3, c)` (matching `threeWave_box_a_sharp` / `threeWave_box_b_sharp_const` / `threeWave_const_one_sharpness_witness`, NOT `max(r1,r2,r3)`!), and run the must-fail control with `(1, 1, Fraction(7, 5), Fraction(1))`.
     - Jet inverse control (`ERR_JET_INV_FAIL`): add `certify_jet_inverse(a, b, order)` computing `jet_mul(a, b, order)` and rejecting when product != identity; hit it with a genuinely perturbed candidate inverse in `verify_must_fail` (keep `jet_inv` singular `a[0]==0` check covered in `test_strike3_r5.py` too!).
     - Curved LvsM / two-form control (`ERR_LVSM_NONZERO` / `ERR_N3_TWOFORM_MISMATCH`): compute `l` and `m` vectors explicitly from `(p, xi, g_xi)` in `verify_curved_LvsM` (and do NOT stop at an early guard before computing `g_K*l + i*(xi . m)`, OR evaluate `verify_curved_LvsM_identity` / `verify_n3_two_form` directly on perturbed `(l, m)` / non-dispersion inputs through the full dot-product computation!). Ensure the total count of distinct named error codes matches the count claimed in stdout and the receipt!
   - **M1 (Non-power-law weights):** In `verify_part_a()`, test `literal_twisted_monopole_energy` against `exact_monopole_energy_formula` and the `monopoleEnergy_depth_sandwich` inequalities across BOTH power-law weights AND at least two arbitrary non-power-law positive weight vectors `w` (for multiple `p, n, d < n`).
   - **M2 (Tamper-resistant `verify_lean_hygiene`):**
     - Implement a depth-tracking nested Lean comment stripper (`/- ... -/` nesting) + string-literal aware scanner (no non-nested regex).
     - Expand banned tokens to check: `sorry`, `admit`, `axiom`, `native_decide`, `Classical.choice`, `import Mathlib`, `Grind.BVDecide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `ofReduceBool`, `trustCompiler`, `debug.skipKernelTC`, and raw home paths (assembled via string concatenation so `verify_strike3.py` itself has zero raw banned tokens!).
     - Parse EVERY public `theorem` name (excluding `private theorem`) from `Strike3/*.lean` (`RatQ`, `BruhatTitsRG`, `TaylorJets`, `WaterWaveJets`, `BernsteinBregman`, `NonVacuity` -> exact set of 246 theorem names), verify 1-to-1 match with `#print axioms` statements in `VerifyAxioms.lean`, AND verify 1-to-1 set equality with the live `lake env lean VerifyAxioms.lean` stdout lines (exact 246/246 match, 0 missing, 0 extra; replace `len(lines) >= 200`!).
     - When `--skip-live-lean` is passed: set `overall_status = "STATIC_ONLY_UNVERIFIED"` (never `"PASS"`), print `"VERIFY INCOMPLETE (STATIC ONLY - NOT VERIFIED)"`, and return exit code `2`!
   - **M4 (Eliminate Python tautologies):**
     - In `verify_curved_LvsM`: compute literal `l_vec = (g_xi, p . xi)` and `m_vec = (-g_xi * p, (1+|p|^2)*xi - (p . xi)*p)` and explicitly evaluate `g_xi * l + i * (xi . m)` rather than `x - x`.
     - In E5 dispersion Hessian check: build the literal `d x d` matrix `H_disp = [[2*|xi|^2*(1 if i==j else 0) - 3*xi[i]*xi[j] ...]]`, and evaluate `u^T H_disp v` via literal double-sum matrix-vector products on `[xi, v_1, ..., v_{d-1}]` (zero hardcoded `3*0*0`!).
     - In Part C 3D Kronecker-Bernstein: evaluate an actual non-uniform 3D tensor-product positive polynomial `c_{i,j,k} > 0` across grid points and verify `min(c) <= val` alongside partition of unity.

3. **Create `test_strike3_r5.py` (100% mutation kill rate):**
   - Header `# SPDX-License-Identifier: MIT`, stdlib `unittest` ONLY, zero floats, zero bare `assert`s, `3x -I` clean (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Test positive verification paths, boundary conditions, every `check_cond` and `if ...: raise VerificationError(...)` site in `verify_strike3.py` (using exact expected error codes, including `--skip-live-lean` exit `2` / `STATIC_ONLY_UNVERIFIED` and tamper-detection tests on temporary/copied inputs where appropriate without modifying bundle files).
   - Verify 100% kill rate (`0` survived, `null_mutant: passed`) via:
     `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_strike3.py --test-cmd "python3 -B -m unittest test_strike3_r5" --guards check_cond --work-root . --add-cwd --max-mutants 0`

4. **Update `STRIKE3_RECEIPT.md` (Peer A H3, L1, L2, L3, Peer B M1, M2, L1):**
   - `<!-- SPDX-License-Identifier: MIT -->` header.
   - Clean mathematical title (NO `"STRIKE-3"`, NO `"track-s246-..."`, NO `"R5"`, NO `"Law-4"`, NO `"N0"`/`"N1"`/`"N2"` internal grading tags, NO `"E1-E6"`, NO `"arXiv:2611.36584v1"`, NO `"3D-global.tex"`, NO `"aleph_0 -> c"`, NO `"m-projection"`).
   - State exact verified theorem count (`246 / 246`), exact verified line counts and SHA-256 checksums for ALL bundle files (computed after all final edits!).

5. **Final checks before finishing:**
   - `lake build` (0 warnings, 0 errors) & `lake env lean VerifyAxioms.lean` (246/246 `<= [propext, Quot.sound]`)
   - `python3 -I -B verify_strike3.py`, `-I -O -B`, `-I -B -W error` (all exit 0, byte-identical)
   - `python3 -I -B -m unittest test_strike3_r5`, `-I -O -B`, `-I -B -W error` (100% pass)
   - `aletheia mutate verify_strike3.py` -> 100% killed, `null_mutant: passed`
   - `rm -rf __pycache__` (zero `.pyc` files left anywhere).
