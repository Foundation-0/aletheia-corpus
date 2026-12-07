Harden the pure-Init Lean 4.36.0 + exact-Q verification bundle in the current working directory (`track-s246-bruhat-tits-kjet-bregman`) to close every finding in:
- `../verification/reports/AUDIT-S246-R1-PEER-A.md` (0C/3H/5M/4L)
- `../verification/reports/AUDIT-S246-R1-PEER-B.md` (0C/0H/2M/1L)

Read both audit reports first, then fix ALL items cleanly (pure math / formal verification ONLY; zero ML/RL; keep Lean pure-Init `v4.36.0` with `packages: []`, zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical.choice`, zero compiler warnings, 100% of public theorems in `VerifyAxioms.lean` strictly `<= [propext, Quot.sound]`):

1. **Licensing, Attribution & Public Hygiene (Peer A H3, Peer B M2 & L1):**
   - Add standard MIT `LICENSE` and `ATTRIBUTION.md` (with `SPDX-License-Identifier: MIT` and real published mathematical papers ONLY with authors/years/arXiv or book citations: Gubser et al. 2017 arXiv:1605.01061, Kozyrev 2002, Bendikov-Grigor'yan-Pittet-Woess 2014, Zakharov 1968, Craig-Sulem 1993, Bernstein 1912, Amari-Nagaoka 2000, Nesterov-Nemirovski 1994; zero third-party code copied; remove bare unlinked repo slugs `ultrametrica`, `atlas-lean`, `teorth/sendov`).
   - Add `SPDX-License-Identifier: MIT` headers to all `.lean`, `.py`, `.toml`, and `.md` files (`lake-manifest.json` and `lean-toolchain` covered by `LICENSE`).
   - Remove `arXiv:2611.36584v1` and `3D-global.tex L2855` everywhere (Peer B M1 + Peer A H2).
   - Remove all internal tracking/methodology IDs from all prose/comments/headers/output: `"STRIKE-3"`, `"track-s246-bruhat-tits-kjet-bregman"`, `"R5"` (in prose; keep the filename `test_strike3_r5.py`), `"Law-4"`, `"N0"`/`"N1"`/`"N1+"`/`"N2"` internal grading jargon, `"E1-E6"`. Keep the Lean library name `Strike3` (`Strike3.lean`, `Strike3/*.lean`, `lakefile.toml`) intact so `lake build` and `--allow-project-import Strike3` work identically.
   - Zero `[REDACTED_SECRET:unix_home_path]`, zero `$HOME/...`, zero model/vendor/CLI names in any file.

2. **Lean Mathematical & Formal Rigor Fixes (Peer A H2, M1, M3, M5, L3, L4):**
   - **H2 (`Strike3/WaterWaveJets.lean`, `Strike3/NonVacuity.lean`, `verify_strike3.py`, `STRIKE3_RECEIPT.md`):** Do NOT claim to refute an unformalized external lemma. Reframe `lem_hw_quadratic_resonance_counterexample` honestly as a sharpness witness showing the constant-1 inequality `min(r1, r2) <= r1 + r2 - r3` (which holds when `r3 <= min(r1, r2)`) fails outside that regime at `r1 = r2 = 1, r3^2 = 2` (bracketed rationally by `7/5` and `10/7`).
   - **M1 (`Strike3/BruhatTitsRG.lean`):** Add `hd : d < L` hypothesis to `monopoleEnergy_depth_sandwich` (and document `d < L` cleanly so `L - d` never silently saturates at `0`). Remove `"aleph_0 -> c"` cardinality overclaim; note natural branching `p >= 2` honestly.
   - **M3 & M5 (`Strike3/TaylorJets.lean`, `Strike3/WaterWaveJets.lean`, `Strike3/BernsteinBregman.lean`):**
     - `TaylorJets.lean`: Prove `jderiv (expJet c) = jscale c (expJet c)` non-tautologically; state honestly that `craigSulemConstJet` proves formal power-series ratio cancellation `R * U^{-1} = d`; describe `jevalPoly_coeff0` accurately as constant-term evaluation (or also add `jevalPoly_add`/`jevalPoly_mul` if straightforward).
     - `WaterWaveJets.lean`: Fix `curved_LvsM_and_l_modulus` so the imaginary part is computed cleanly from `dotQ`/`vecSubQ` (not `x - x` tautology). Fix `n2_simple_null_vanishing` so the vanishing wavevector comes from `vecAddQ xi (vecNegQ xi)` (not raw `0`!). Reframe `fourWave_three_coincident_obstruction`, `g1Sym_self_adjoint`, and `g2SymClosed_self_adjoint_and_gauge` docstrings honestly as algebraic kernel identities/obstructions without claiming PDE derivations or constrained norms. In `dispersion_hessian_signature`, also prove explicit orthogonality + positive form for the `(d - 1)` explicit basis vectors `tanBasis xi k` (for `1 <= k < d` when `xi 0 != 0`) or state the general orthogonal subspace signature accurately without overclaiming.
     - `BernsteinBregman.lean`: In `bivariate_dikin_product_bernstein_cert`, prove BOTH lower (`1/4 <=`) AND upper (`<= 121/36`) bounds AND prove the factorization `bernEval2 2 2 (fun i j => c i * c j) tx ty = bernEval1 2 c tx * bernEval1 2 c ty`. Remove unproved `"m-projection"` and `"phase boundary"` overclaims in docstrings (describe `p_ext = 2q* - p_int` accurately as linear reflection).
     - Ensure `VerifyAxioms.lean` lists 100% of all public `theorem`s (exact 1-to-1 match with all 6 `Strike3/*.lean` modules).

3. **Python Exact-Q Verifier (`verify_strike3.py`) & `test_strike3_r5.py` (Peer A H1, M1, M2, M4):**
   - **H1:** Rewrite the adversarial must-fail controls in `verify_strike3.py` so EVERY failure hits a real computational path (no synthetic early input guards or straw-man helpers):
     - Critical/supercritical pinch control (`ERR_CRITICAL_OR_SUPERCRITICAL_PINCH`): iterate `schur_res(p, rho, L)` inside `certify_uniform_resistance_bound(p, rho, claimed_bound, max_depth)` and reject when `R_L >= claimed_bound`.
     - Constant-1 3-wave control (`ERR_QUAD_RESONANCE_CONST1_VIOLATED`): evaluate the exact Lean inequality `c * min(r1, r2) <= r1 + r2 - r3` in a unified `certify_box_inequality(r1, r2, r3, c)` (passing `c = Fraction(1)` at `(1, 1, 7/5)`).
     - Jet inverse control (`ERR_JET_INV_FAIL`): pass an explicit candidate inverse `b` to `certify_jet_inverse(a, b, order)` so the actual `jet_mul(a, b, order)` loop detects non-identity; keep `jet_inv` singular-constant refusal covered in `test_strike3_r5.py`.
     - Curved LvsM / two-form control (`ERR_LVSM_NONZERO` or `ERR_N3_TWOFORM_MISMATCH`): feed valid inputs into the actual matrix/bilinear evaluation (without tripping an early guard before computation) so the real computation detects non-zero residual.
   - **M1:** Test `literal_twisted_monopole_energy` against `exact_monopole_energy_formula` and `monopoleEnergy_depth_sandwich` across BOTH power-law weights AND multiple arbitrary non-power-law positive weights `w`.
   - **M2 (`verify_lean_hygiene`):**
     - Replace `len(lines) >= 200` with exact theorem-name extraction across `Strike3/*.lean` matched 1-to-1 against `VerifyAxioms.lean` AND live `lake env lean VerifyAxioms.lean` output.
     - Make `--skip-live-lean` exit non-zero (e.g. `2`) and report `"STATIC_ONLY_UNVERIFIED"` (never `"PASS"`).
     - Expand banned tokens to include `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`, `ofReduceBool`, `trustCompiler`, `debug.skipKernelTC`, `sorry`, `admit`, `native_decide`, `Classical.choice`, `import Mathlib`, `Grind.BVDecide`, `/home/` (constructed cleanly without literal `/home/` or bare banned literals).
     - Use a depth-tracking nested Lean comment stripper (`/- ... -/` nesting) + string-literal aware scanner instead of non-nested regex.
   - **M4:** Build the literal `d x d` `H_disp` matrix in E5 and compute `u^T H_disp v` via literal matrix-vector products (no hardcoded `3*0*0`); evaluate a concrete non-uniform 3D tensor-product Bernstein polynomial in Part C; compute `verify_curved_LvsM` from real `(V,B)` linear expressions (no `x - x`).
   - **Create `test_strike3_r5.py`:** Pure `unittest` suite (zero floats, zero bare `assert`s, 3x `-I` clean) covering all positive paths, all edge cases, and killing **100% (`0` survived, `null_mutant: passed`)** of all mutants in:
     `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_strike3.py --test-cmd "python3 -B -m unittest test_strike3_r5" --guards check_cond --work-root . --add-cwd --max-mutants 0`
   - Update `STRIKE3_RECEIPT.md` with exact verified theorem count, exact file line counts, exact SHA-256 checksums for ALL bundle files, and clean public descriptions.

4. **Final Verification:**
   Run in this directory before finishing:
   - `lake build` (0 warnings, 0 errors)
   - `lake env lean VerifyAxioms.lean` (every public theorem `<= [propext, Quot.sound]`)
   - `python3 -I -B verify_strike3.py`, `python3 -I -O -B verify_strike3.py`, `python3 -I -B -W error verify_strike3.py` (byte-identical PASS)
   - `python3 -I -B -m unittest test_strike3_r5`, `-I -O -B`, `-I -B -W error` (100% PASS)
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_strike3.py --test-cmd "python3 -B -m unittest test_strike3_r5" --guards check_cond --work-root . --add-cwd --max-mutants 0` (100% killed, null_mutant passed)
   - `rm -rf __pycache__` and ensure zero `.pyc` files remain.
   Report a concise summary of changes and exact observed verification counts.
