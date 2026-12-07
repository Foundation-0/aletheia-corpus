Work strictly as ONE agent; NEVER invoke workflow/subagent tools, NEVER modify any files, and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-2 blinded static audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle in the current working directory.
Note: Shell execution is intentionally disabled by harness policy for read-only isolation; independent execution gates (`lake build`, `VerifyAxioms.lean`, `3x -I`, AST mutation suite) run separately in the external harness. Record the read-only scope honestly as a scope note, and do NOT classify lack of shell access itself as a High/Medium bundle defect.

Read ALL 15 files in full using parallel read calls:
- `LICENSE`, `ATTRIBUTION.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `StrassenSpectrumDSI.lean`, `VerifyAxioms.lean`
- `StrassenSpectrumDSI/RatQ.lean`, `StrassenSpectrumDSI/StrassenSpectrum.lean`, `StrassenSpectrumDSI/Chi2DPIPolymatroid.lean`, `StrassenSpectrumDSI/ThreeRegimeChannels.lean`, `StrassenSpectrumDSI/RatBetTreeDSI.lean`
- `verify_strassen_spectrum_dsi.py`, `test_strassen_spectrum_dsi_r5.py`, `VERIFICATION_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Verify ZERO `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `by_cases`, `by_contra`, `Int.le_total`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib dependencies in code (all case splits use decidable `if h : ... then ... else ...`).
   - Verify `VerifyAxioms.lean` covers ALL 197 non-private theorems and 95 `def`/`abbrev`/named `instance` declarations (292 total `#print axioms` targets), matching `VERIFICATION_RECEIPT.md`.
   - Verify closure of all prior Lean findings: `strassen_catalyst_comparison_sound` scoped as soundness-only (not converse Positivstellensatz, `RatSpectralPoint` rational-only, `PreorderedCommSemiring` caveats stated); `strassenCert` / `strassen_cert_correct` linked through `strassen_mm222_exact_identity` and `strassen_mm222_spectral_bound` with honest `hrank` model hypothesis; `z2_asymptotic_amortization_witness` exercising `asymptotic_amortization_sound`; `concrete_fibring_strict_drop_witness` including all 4 determinacy equalities; `ThreeRegimeChannels` rescoped honestly as classical finite-state doubly-stochastic Markov channels (no quantum/SBS/Quantum-Darwinism overclaim); `period2_chebyshev_periodic` honestly scoped as first-order `x_{k+1}+x_k=0` (`p in {3,4,6}` second-order Chebyshev); `period3_chebyshev_periodic_and_hankel` scoped as period dividing 3; `eprocess_step_expect_le` docstring accurate.
2. **Mathematical Exactness & Law-4 Prior-Art Honesty:**
   - Check Parts A, B, C, D mathematical exactness and non-vacuity.
   - Verify honest `N0`/`N1` tags citing Strassen (1969, 1988), Zuiddam (2018), Fujishige (2005), Gowers-Green-Manners-Tao, Riedel-Zurek (2011), Horodecki-Korbicz-Horodecki (2015), Ville (1939), Ramdas-Grunwald-Vovk-Shafer, Chebyshev, Prony/Hankel, with NO uncitable 2026 preprint and zero `N2` overclaiming.
3. **Python Verifier (`verify_strassen_spectrum_dsi.py`) & R5 Suite (`test_strassen_spectrum_dsi_r5.py`) Rigor:**
   - Verify exact `Fraction`/`int` arithmetic (zero floats, zero bare `assert`s), strict `require_fraction`/`require_exact_int` on `p`, `q`, `gamma`, `n`, and fail-closed `chi2_div` (`q_j <= 0` refused, zero-mass output rows handled explicitly).
   - Verify R5-1 (`N x N` where `X*C = Y*C`, `phi(X) > phi(Y)`, `phi(C) = 0`), R5-2 (`N_{<=100}` setup verifying `C*X > C*Y` before failing `a'+w`), and R5-7 (`gamma=0` doubly-stochastic identity hitting strict contraction/uniqueness check) plus R5-3,4,5,6,8,9 all build genuine objects and hit real semantic checks, and verify no tautological positive checks remain.
   - Verify hardened Lean audit in Python: nested comment/string/char stripper, word-boundary banned-token set, declaration parser (`private`/`protected`/`@[...]`), set equality against `VerifyAxioms.lean`, SHA-256 receipt manifest binding, `lake build` before live check, `--static-only` returning `STATIC_ONLY_UNVERIFIED` (exit 2, never `PASS`), and `GATE_MANIFEST` gate-injection tests in `test_strassen_spectrum_dsi_r5.py`.
4. **Public Hygiene & Licensing:**
   - Verify ZERO raw unix home paths (`/home/`, `/Users/`, `/root/`), ZERO `$HOME` paths, ZERO internal tracking IDs (including `Strike4`/`strike4`/`STRIKE*`/`track-s*`/`LOCK-*`/`SLOT-*` in filenames or contents), ZERO internal tool names, ZERO model/vendor names, clean MIT `LICENSE`, accurate `ATTRIBUTION.md`, and `SPDX-License-Identifier: MIT` headers across `.lean`, `.py`, `.toml`, and `.md` files.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings (or explicit `None` if clean) with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
