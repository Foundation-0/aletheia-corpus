Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-2 blinded audit of a self-contained Lean 4.36.0 + exact-Q(i) Python verification bundle located in `$HOME/.cache/aletheia-snaps/s245_audit_r2/`.

Do NOT modify any files. Read all `.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `verify_strike2.py`, `test_strike2_r5.py`, `STRIKE2_RECEIPT.md`, `ATTRIBUTION.md`, and `LICENSE` files in `$HOME/.cache/aletheia-snaps/s245_audit_r2/` using parallel read calls.

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:** Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, or Mathlib dependencies. `VerifyAxioms.lean` covers all 46 headline theorems cleanly. No vacuous/tautological theorem signatures.
2. **Mathematical Exactness & Law-4 Prior-Art Honesty:** Check `GaussInt`, `RatQI`, `KahlerSchur`, `SingularAssociator`, `CholeskyDD` (`LDL^T`), `PTKrein`; verify novelty tags (`N0`/`N1`) honestly cite Albert (1969), Ostrowski, Yongge Tian (2004-2010), and Anderson-Trapp without overclaiming.
3. **Python Verifier & R5 Mutation Suite Rigor:** Zero floats, zero bare `assert`s; verify R5 negative controls genuinely test non-PSD witnesses (`x^T Z x < 0`, `x^* M x < 0`) and real range-violating associator inputs (zero tautologies or still-PSD controls); check `test_strike2_r5.py` mutation coverage soundness.
4. **Public Hygiene & Licensing:** Zero raw unix home paths, zero `$HOME/...` paths, zero internal tracking IDs, zero model/vendor names, clean MIT `LICENSE` + `ATTRIBUTION.md` + SPDX headers.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
