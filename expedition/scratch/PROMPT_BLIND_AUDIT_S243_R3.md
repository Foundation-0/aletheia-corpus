You are an independent adversarial mathematical and formal-verification auditor performing a strict, blinded, read-only confirmation audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle located in the directory `$HOME/.cache/aletheia-snaps/s243_r3_audit/` (absolute path: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/s243_r3_audit/`).

Work strictly as ONE agent. Do NOT modify, create, or delete any files. Read ALL 17 files in that directory using parallel read calls: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `LICENSE`, `README.md`, `ATTRIBUTION.md`, `VERIFICATION_RECEIPT.md`, `SchurSteklov.lean`, `VerifyAxioms.lean`, all 6 files under `SchurSteklov/`, `verify_schur_steklov.py`, and `test_schur_steklov_controls.py`.

This bundle is a candidate for PUBLIC RELEASE. Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):

1. **Public-Release Hygiene (release-blocking):**
   - ANY internal workflow/tracking tags, codename identifiers, working-group labels, round/revision markers, or external tool/CLI/model/vendor names in ANY file (Lean docstrings/comments, Python comments/docstrings, README, receipt, attribution)?
   - Any raw unix home paths, user names, machine names, or environment leaks?
   - Filenames and cross-references consistent (no stale or missing references)?
   - LICENSE complete; ATTRIBUTION complete (upstream repo URL + commit + DOI + license split including the CC BY 4.0 license-text link; bibliographic references for all classical prior art; paper line locators for every cited upstream theorem)?

2. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Toolchain exactly `leanprover/lean4:v4.36.0`, `"packages": []`, zero Mathlib/external imports?
   - ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `set_option`, `Classical`, `ofReduceBool`, `trustCompiler`, `by_cases`, `noncomputable`, or `#eval` outside comments/docstrings?
   - Does `VerifyAxioms.lean` `#print axioms` EVERY exported public theorem 1-to-1 (66+27+28+31+10+68 = 230, no misses, no extras)? Permitted axioms ONLY `[]`, `[propext]`, `[propext, Quot.sound]`?
   - Inspect headline theorem signatures for vacuity, tautology, degenerate/unused hypotheses, or hidden weakening (e.g., missing `1 ≤ M` / torsion-free / cancellation bounds, claiming "all even N" while only proving finite cases, or an over-weakened rationality definition).

3. **Mathematical Exactness & Honest Scope:**
   - Spot-recompute by hand: Schur diagonal `S_0 = (2M²+6M+1)/(3(M+1))` for small M; the N=12 row `[109/21, -8/7, -8/21, -2/7, -8/21, -8/7]`; the N=10 (√5) obstruction; the Archimedes envelopes `49/242 = 2/(22/7)²` and `10082/49729 = 2/(223/71)²`; the odd-Basel bracket `(223/71)²/8 < π²/8 < (22/7)²/8`; the Steklov defect-ratio sandwich `1 + t/3 ≤ t/s ≤ 1 + t/(3−t)`; and the A12 forcing `F = 3·5 + (−2)·11 = −7`.
   - Docstring honesty: solver/fixed-point/step-count claims match what the theorems actually prove; algebraic-vs-analytic and rational-π scope boundaries stated honestly; tested-N lists consistent between README, receipt, and verifier.

4. **Exact-Q Python Verifier & Negative Controls:**
   - Zero floats/complex literals and zero `math` imports, zero bare asserts (both scripts AST-self-checked)?
   - All 10 negative perturbation controls genuinely domain-valid inputs reaching the real named checks with distinct error codes?
   - Banned-token scanner complete (`#eval`, `open Classical`/`Classical.`, `Std`/`Lake`/`Lean` imports, …)?
   - Boundary test-suite coverage: M=1, N=2, K=1, t endpoints, exact sandwich endpoints, every refusal guard including the mocked Lean-runner branches?

5. **Receipt/README claims vs. actual content:** theorem counts, the per-module axiom split table, control names/codes, and the file manifest — all consistent with the actual files?

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PUBLIC_RELEASE_READY: YES/NO` line.
