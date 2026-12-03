Work strictly as ONE agent; NEVER invoke workflow/subagent tools and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-2 blinded static audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle in the current working directory.

Do NOT modify any files. Read ALL 16 files in full (use parallel read calls):
- `LICENSE`, `ATTRIBUTION.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `Strike3.lean`, `VerifyAxioms.lean`, `STRIKE3_RECEIPT.md`
- `Strike3/RatQ.lean`, `Strike3/BruhatTitsRG.lean`, `Strike3/TaylorJets.lean`, `Strike3/WaterWaveJets.lean`, `Strike3/BernsteinBregman.lean`, `Strike3/NonVacuity.lean`
- `verify_strike3.py`, `test_strike3_r5.py`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `debug.skipKernelTC`, or Mathlib dependencies.
   - Verify `VerifyAxioms.lean` `#print axioms` lists EVERY public theorem across all 6 `Strike3` modules (`246 / 246`), with zero omissions or extra commands.
   - Inspect theorem signatures and proofs for vacuity, tautology, degenerate hypotheses, unused arguments, or docstring/naming overclaims vs proved statements.
2. **Mathematical Exactness & Scope Honesty:**
   - **Part A (`BruhatTitsRG.lean`):** Check `star_schur_elim_exact`, `schurRes_eq_geomSum` / `schurRes_semigroup` / `schurRes_cleared_closed_form`, subcritical bound/Cauchy convergence (`rho < p`) vs critical/supercritical divergence (`rho >= p`), `subtreeEffRes_peel` & `monopoleEnergy_depth_sandwich` (with `hd : d < L`), `monopoleEnergy_root_exact`, and `bruhat_tits_monopole_continuum_dichotomy`.
   - **Part B (`TaylorJets.lean`, `WaterWaveJets.lean`):** Check `Q[[eps]]` ring laws & `jinv`, `jevalPoly_coeff0`, Leibniz/power rules, `jderiv_expJet`, `craig_sulem_const_shift_exact`; 3-wave `vec_cauchy_schwarz_sq`, `threeWave_nonresonance`, `threeWave_box_a_sharp`, `threeWave_box_b_sharp_const`, `threeWave_const_one_sharpness_witness`; 4-wave `fourWave_Rnt_exact` & `fourWave_three_coincident_obstruction`; `(V,B)` Schur inverse `vb_schur_inverse_exact`, `clearedLvsM_eq_bilinear`, `curved_LvsM_and_l_modulus`, `n2_simple_null_vanishing`, `n3_eta_two_form_equivalence`; `g1Sym` & `g2SymRec`/`g2SymClosed` algebraic identities; `double_null_2jet_polarization` & `dispersion_hessian_signature` (with explicit `tanBasis`); scaling `scaling_deltaS_dim_independent` & `scaling_thresholds_exact`. Verify scope boundaries are stated honestly.
   - **Part C (`BernsteinBregman.lean`):** Check univariate/bivariate/m-variate Kronecker-Bernstein positivity (`bernEval1_*`, `bernEval2_product_factor`, `kronecker_bernstein_*`), Bregman 3-point identity, `E_cone` quartic `F_4` `[8,16,24,30,24]` factorization & lower bound `2/5 (u-2v)^2 u^4`, linear reflection `p_ext = 2q* - p_int`, width-1/8 patch, Dikin `[1/2, 5/6, 11/6]` bounds, and `bivariate_dikin_product_bernstein_cert` factorization & `[1/4, 121/36]` bounds.
   - **Non-Vacuity (`NonVacuity.lean`):** Check concrete witnesses and adversarial refutations.
3. **Exact-Q Python Verifier (`verify_strike3.py`) & Unit/Mutation Suite (`test_strike3_r5.py`):**
   - Verify exact `Fraction`/`int` arithmetic (zero floats, zero bare `assert`s, zero tautologies).
   - Verify ALL 11 domain-valid must-fail controls hit real computational paths (not early input guards or straw-man helpers) and match the exact Lean inequalities; verify literal twisted Laplacians test both power-law and non-power-law weights; verify literal `d x d` Hessian matrix multiplication and non-uniform 3D tensor-product Bernstein checks.
   - Verify `verify_lean_hygiene` tamper-resistance: depth-tracking nested Lean comment + string-literal stripper, expanded banned-token scan, exact 1-to-1 `246`-theorem coverage check, and non-PASS exit code `2` (`STATIC_ONLY_UNVERIFIED`) under `--skip-live-lean`.
   - Verify `test_strike3_r5.py` covers positive, boundary, and all rejection/guard paths cleanly.
4. **Licensing, Citations & Public Hygiene:**
   - Check `LICENSE` (MIT), `ATTRIBUTION.md`, SPDX headers across `.lean`/`.py`/`.toml`/`.md`, and verifiable real mathematical citations (zero fabricated/unverifiable references, zero unlinked repo slugs).
   - Check for ANY raw home paths (`[REDACTED_SECRET:unix_home_path]`, `$HOME`), internal project/track/process identifiers, or stale counts/hashes in `STRIKE3_RECEIPT.md`.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
