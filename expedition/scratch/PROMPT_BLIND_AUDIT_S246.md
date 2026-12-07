Work strictly as ONE agent; NEVER invoke workflow/subagent tools and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-1 blinded audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle in the current working directory.

Do NOT modify any files. Read ALL files in full using parallel read calls:
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `Strike3.lean`, `VerifyAxioms.lean`
- `Strike3/RatQ.lean`, `Strike3/BruhatTitsRG.lean`, `Strike3/TaylorJets.lean`, `Strike3/WaterWaveJets.lean`, `Strike3/BernsteinBregman.lean`, `Strike3/NonVacuity.lean`
- `verify_strike3.py`, `STRIKE3_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib dependencies.
   - Verify `VerifyAxioms.lean` `#print axioms` coverage against EVERY exported theorem claimed in `STRIKE3_RECEIPT.md` (all 241 theorems, plus check for unprinted public theorems/instances).
   - Inspect EVERY major theorem signature carefully for vacuity, tautology, degenerate hypotheses, unused arguments, or hidden weakening (e.g., `False -> P`, `x == x`, missing positivity/denominator/dimension guards, or naming/docstring overclaims vs proved statement).
2. **Mathematical Exactness of Claims:**
   - **Part A (`BruhatTitsRG.lean`):** Check `star_schur_elim_exact`, geometric resistance `schurRes_eq_geomSum` / `schurRes_semigroup` / `schurRes_cleared_closed_form`, subcritical uniform bound & Cauchy convergence (`rho < p`) vs critical/supercritical divergence (`rho >= p`), arbitrary-depth Kirchhoff sandwich `monopoleEnergy_depth_sandwich`, exact root-edge law `Phi = 4(p-1)/(p R_L)`, and `bruhat_tits_monopole_continuum_dichotomy`.
   - **Part B (`TaylorJets.lean`, `WaterWaveJets.lean`):** Check all-order `Q[[eps]]` ring & `jinv` (`(a * a^-1)_k = delta_{k,0}`), Leibniz/power rules, Craig-Sulem shift `G_0(h) = d, G_k(h) = 0 (k >= 1)`, and E1-E6 (Cauchy-Schwarz, 3-wave non-resonance, `lem_hw_quadratic_resonance_counterexample` at `(1,0),(1,0),(2,0)`, 4-wave `R_nt` + 3-coincident obstruction, `(d+1)x(d+1)` `(V,B)` Schur inverse, `LvsM`, `N^[3]_eta` `Form1 = Form2`, `G1/G2` self-adjointness, 2-jet dispersion Hessian signature `(d-1, 0, 1)`, scaling `Delta s = 1/4 - 1/p_u`). Verify scope honesty (finite algebraic invariants only, not continuous PDE well-posedness).
   - **Part C (`BernsteinBregman.lean`):** Check univariate/bivariate/m-variate Kronecker-Bernstein positivity (`bernEval*`, `kronecker_bernstein_*`), Bregman 3-point identity, `E_cone = {q_3^2 = q_1^2 + q_2^2}` quartic `F_4` Bernstein coefficients `[8, 16, 24, 30, 24]` & lower bound `2/5 (u-2v)^2 u^4`, exterior sign-reversal, `e`-flat `F_3` zero-defect control, width-1/8 patch around `(3,2) -> (5,12,13)`, and Dikin Hessian `[1/2, 5/6, 11/6]` bounds.
   - **Non-Vacuity (`NonVacuity.lean`):** Check concrete witnesses and adversarial refutations.
3. **Exact-Q Python Verifier (`verify_strike3.py`) Rigor:**
   - Verify exact `Fraction` / `int` arithmetic (zero floats, zero bare `assert`s, zero tautologies).
   - Verify ALL 9 R5 must-fail controls are genuinely domain-valid inputs hitting real verifiers (not synthetic early range rejections or self-throws).
   - Check input validation fail-closedness, 16 literal twisted Laplacians check, 49-coeff degree-(6,6) bivariate Bernstein conversion (`min = 3036929493/2097152`), and tamper-resistance of `verify_lean_hygiene` (banned tokens, `--skip-live-lean`, exact theorem coverage vs `>= 200`).
4. **Law-4 Prior-Art (`N0`/`N1`/`N2`) & Public Hygiene / Licensing:**
   - Check novelty tags (`N0`/`N1`/`N1+`/`N2` candidate) and citations (Gubser et al., Kozyrev, Bendikov et al., Zakharov, Craig-Sulem, Ifrim-Pineau-Tataru, Bernstein, Sendov, Amari-Nagaoka, Nesterov-Nemirovski) for honest scope boundaries.
   - Check for ANY raw unix home paths (`[REDACTED_SECRET:unix_home_path]`), `$HOME/...` paths, internal tracking IDs (e.g., `track-s*`, `STRIKE*`, `LOCK-C*`), or missing `LICENSE` / `ATTRIBUTION.md` / SPDX headers.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
