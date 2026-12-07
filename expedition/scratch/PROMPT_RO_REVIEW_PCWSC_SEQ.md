# Read-Only Adversarial Self-Review: `EXP-PC-WSC-SEQ`

Inspect `$HOME/Projects/expedition/studies/pc-wsc-seq/` in READ-ONLY mode and audit every deliverable for P0 (critical soundness/fabrication), P1 (misattribution, overclaim, broken gate, non-trivial defect), and P2 (minor hygiene/clarity).

## Files to Inspect
1. `lean/PCWSCSeqDepthCert.lean`, `lean/VerifyAxioms.lean`, `lean/axioms.log`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`
2. `artifacts/smollm2_seq_depth_cert.lean`, `artifacts/smollm2_seq_depth_cert.axioms.log`
3. `pcwsc_seq_oracle.py`, `pcwsc_seq_cert_emitter.py`, `pcwsc_seq_lab.py`, `pcwsc_seq_real.py`, `pcwsc_seq_verify.py`, `test_pcwsc_seq.py`
4. `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`

## Checklist
1. **Lean Purity & Coverage:** Confirm `lean/PCWSCSeqDepthCert.lean` (`>= 100` public theorems) and `artifacts/smollm2_seq_depth_cert.lean` have zero `sorry`/`admit`/`axiom`/Mathlib, literal `[]` axioms in `axioms.log`, `"packages": []`, and non-vacuous theorem statements (telescopic depth-L bound, stale-vs-recalibrated leakage, error absorption, OVERFIT_OBSTRUCTION boundary, bit-budget parity).
2. **Exact-Q & Python Hygiene:** Confirm `pcwsc_seq_oracle.py` has ZERO floats, ZERO bare `assert`s, strict `type(x) is int`, and `test_pcwsc_seq.py` contains `>= 10` domain-valid planted-fault mutants (no tautological `f(x)==f(x)` or self-throwing checks).
3. **Honest Reporting & Zero Overclaims:** Confirm `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` accurately report ALL numbers from `artifacts/pcwsc_seq_synthetic_results.json` and `artifacts/pcwsc_seq_real_results.json`, honestly flag `PARTIAL/FRAGILE` + `OVERFIT_OBSTRUCTION` where `S3` worsens held-out `SmolLM2-360M` PPL/KL vs `S2`, and never misattribute Python values as Lean-certified or vice versa.
4. **Hygiene:** Confirm zero host path literals, zero `.lake/` directories, zero `__pycache__`, zero weights/ELF files.

Output a concise review verdict (`PASS` or `REVISE`), exact P0/P1/P2 counts, and bulleted findings with file:line citations (<= 25 lines).
