Work strictly as ONE agent; NEVER invoke workflow/subagent tools and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-1 blinded audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle in the current working directory.

Do NOT modify any files. Read ALL files in full using parallel read calls:
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `Strike4.lean`, `VerifyAxioms.lean`
- `Strike4/RatQ.lean`, `Strike4/StrassenSpectrum.lean`, `Strike4/Chi2DPIPolymatroid.lean`, `Strike4/ThreeRegimeChannels.lean`, `Strike4/RatBetTreeDSI.lean`
- `verify_strike4.py`, `STRIKE4_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib dependencies.
   - Verify `VerifyAxioms.lean` `#print axioms` coverage against EVERY exported theorem claimed in `STRIKE4_RECEIPT.md` (no unchecked theorems or instances).
   - Inspect EVERY major theorem signature carefully for vacuity, tautology, degenerate hypotheses, unused arguments, or hidden weakening (e.g., `False -> P`, `x == x`, missing positivity/stochasticity/submodularity/non-zero guards, finite-case vs universal quantifiers, or naming/docstring overclaims vs proved statement).
2. **Mathematical Exactness of Claims:**
   - **Part A (`StrassenSpectrum.lean`):** Check `PreorderedCommSemiring`, `RatSpectralPoint`, `catalytic_obstruction_sound`, `additive_multiplicative_catalyst_sound`, `strassen_catalyst_comparison_sound` (including the `a' + w` bound necessity), zero-log Bernoulli `asymptotic_amortization_sound`, Strassen `<2,2,2>` 7-product identity & spectral bound, `Z2Semiring`, and `TensorProfile` (`4 <= phi <= 7`).
   - **Part B (`Chi2DPIPolymatroid.lean`):** Check arbitrary-`n` `weighted_cauchy_schwarz_sos` / `_le`, `chi2_row_contraction`, `chi2_dpi`, and `chi2_dpi_exact_drop` (including zero-mass output rows and `q > 0` positivity guard); check `RatPolymatroid` `condMutualInfo_nonneg`, `polymatroid_chain_rule`, `polymatroid_fibring_identity`, `polymatroid_fibring_drop_le`, and the `Q^4` witness (`I_h = 1`).
   - **Part C (`ThreeRegimeChannels.lean`):** Check general-`n` `depolChannel` doubly-stochastic + `(1 - gamma)^2` contraction + unique fixed point, `bcastBlockChannel4` idempotence + orthogonal block supports + copy subalgebra + `classicalCopy2to4_preserves_chi2`, general-`n` `permChannel` isometry + `catCycleChannel4` + `catBlockSwapChannel4` marginal invariance, and `three_regime_channel_separation`.
   - **Part D (`RatBetTreeDSI.lean`):** Check `stoppedExpect_le_root`, `mul_hitProb_le_stoppedExpect`, `rat_bet_tree_finite_hitting_bound` (`hitProb t T <= z / T`), e-process step bound (`lam in [0, 1]`, `s >= -1`), period-`{2,3,4,6}` Chebyshev periodicity + order-3 Hankel determinant vanishing, and tight `T = 20` witness.
3. **Exact-Q Python Verifier (`verify_strike4.py`) Rigor:**
   - Verify exact `Fraction` / `int` arithmetic (zero floats, zero bare `assert`s, zero tautologies).
   - Verify ALL 9 R5 must-fail controls are genuinely domain-valid perturbations hitting the real verifiers (not trivial early range rejections or self-throws).
   - Check input validation fail-closedness (e.g., rejecting `bool` as `int`, `float`, NaN/Inf) and whether Lean execution checks in `verify_strike4.py` are tamper-resistant.
4. **Law-4 Prior-Art (`N0`/`N1`/`N2`) & Public Hygiene / Licensing:**
   - Check novelty tags and citations (Strassen, Zuiddam, Fujishige, Gowers–Green–Manners–Tao, Riedel–Zurek, Horodecki–Korbicz–Horodecki, Ville, Ramdas–Grunwald–Vovk–Shafer, Chebyshev/Prony-Hankel) for honest scope boundaries with zero overclaiming.
   - Check for ANY raw unix home paths (`[REDACTED_SECRET:unix_home_path]`), `$HOME/...` paths, internal tracking IDs (e.g., `track-s*`, `STRIKE*`, `LOCK-C*`, `SLOT-C*`), or missing `LICENSE` / `ATTRIBUTION.md` / SPDX headers.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
