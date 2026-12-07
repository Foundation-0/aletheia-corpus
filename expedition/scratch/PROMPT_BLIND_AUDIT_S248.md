Work strictly as ONE agent; NEVER invoke workflow/subagent tools and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-1 blinded audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle in the current working directory.

Do NOT modify any files. Read ALL files in full using parallel read calls:
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `RatQ.lean`, `BoltzmannLumpability.lean`, `HarderNarasimhanPolygon.lean`, `MetaObserverShield.lean`, `VerifyAxioms.lean`
- `verify_strike5_6.py`, `STRIKE5_6_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib dependencies. (Carefully distinguish datatype constructor identifiers like `AxiomId.sorryAx` inside a model from actual Lean axioms.)
   - Verify `VerifyAxioms.lean` `#print axioms` coverage against EVERY exported theorem claimed in `STRIKE5_6_RECEIPT.md` (no unchecked theorems or instances).
   - Inspect EVERY major theorem signature carefully for vacuity, tautology, degenerate hypotheses, unused arguments, or hidden weakening (e.g., `False -> P`, `x == x`, missing positivity/stochasticity/detailed-balance/concavity/submodularity guards, or naming/docstring overclaims vs proved statement).
2. **Mathematical Exactness of Claims:**
   - **`RatQ.lean`:** Check constructive rational field axioms (`mul_inv_cancel`, `div_mul_cancel`), finite sums (`finSum_comm`, `finSum_fiber`), and `Q[X]` Ruffini root-count rigidity (`eval_sub_eq_mul_quotLinear`, `poly_eval_zero_of_roots`).
   - **`BoltzmannLumpability.lean`:** Check `intertwiner_iff_kemeny_snell`, `lumped_isMarkovKernel`, `lumpability_semigroup` (`P^k V = V Pbar^k`), `lumpability_shadow_evolution`, `lumped_detailed_balance`, `lumped_boltzmann_equilibrium`, `boltzmann_lumpability_all_beta` (`2*C_max+1` distinct `q` implies all `q`), and the 3-state obstruction witness (`witness3_p2_obstruction`, `witness3_step1_agrees_step2_leaks`: `8/36` vs `9/36`, defect `1/36`).
   - **`HarderNarasimhanPolygon.lean`:** Check cleared-denominator (zero-division) slope ordering, mediant cross-identities, `strictSlopesDec_subchain_strict_domination`, `hn_global_upper_envelope`, `hn_filtration_unique`, constructive greedy existence (`bestNextAux_spec`, `hnFiltration_isHN`, `hn_exists_unique`), `strictly_concave_full_chain_is_unique_hn`, and `polymatroid_fibring_identity`.
   - **`MetaObserverShield.lean`:** Check 3-tier axiom lattice (`tierJoin_comm/assoc/le_iff/mono`, `classifyProfile_*`), fail-closed `ctorIdx._impl` filter (`ctorIdxImpl_accepted`, `user_implementedBy_rejected`, `unsafe_decl_rejected`, `extern_stub_rejected`, `forged_ctorIdx_rejected`), and semantic + decidable `R4/R5/R6/R7` + witness non-vacuity guard (`certifiedClaim_*`, `nonVacuousStmt_sound`, `cut_preserves_witness_sat`).
3. **Exact-Q Python Verifier (`verify_strike5_6.py`) Rigor:**
   - Verify exact `Fraction` / `int` arithmetic (zero floats, zero `ast.Div` if disallowed, zero bare `assert`s, zero tautologies).
   - Verify ALL 18 R5 must-fail controls are genuinely domain-valid inputs hitting the real checkers (not trivial early range rejections or self-throws).
   - Check the independent `formal-claims-audit` schema validator (strict duplicate-key / `NaN` / `Infinity` / 40-hex commit / 13-key checks) and the Lean static scan + `VerifyAxioms.lean` parser.
4. **Law-4 Prior-Art (`N0`/`N1`/`N2`) & Public Hygiene / Licensing:**
   - Check novelty tags and citations (Kemeny–Snell 1960, Harder–Narasimhan 1975, Bost/Grayson, Fujishige 2005) for honest scope boundaries with zero overclaiming.
   - Check for ANY raw unix home paths (`[REDACTED_SECRET:unix_home_path]`), `$HOME/...` paths, internal tracking IDs (e.g., `track-s*`, `STRIKE*`, `LOCK-C*`), or missing `LICENSE` / `ATTRIBUTION.md` / SPDX headers.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
