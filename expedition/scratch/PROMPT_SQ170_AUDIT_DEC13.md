You are an independent read-only technical auditor performing a strict adversarial review of the study package under `studies/strike-e-qwen4-35b-moe/` in the current working directory.

You only have the `read_file` tool (no shell/bash). Issue parallel `read_file` calls in batches so you finish thoroughly and efficiently well within your turn and time budget.

### File Manifest (relative to current working directory)
- `studies/strike-e-qwen4-35b-moe/STUDY.md` (130 lines)
- `studies/strike-e-qwen4-35b-moe/preregistration.json` (121 lines)
- `studies/strike-e-qwen4-35b-moe/SHA256SUMS` (15 lines)
- `studies/strike-e-qwen4-35b-moe/check.sh` (54 lines)
- `studies/strike-e-qwen4-35b-moe/.gitignore` (2 lines)
- `studies/strike-e-qwen4-35b-moe/python/verify_strike_e_receipts.py` (577 lines)
- `studies/strike-e-qwen4-35b-moe/python/test_mutants.py` (287 lines)
- `studies/strike-e-qwen4-35b-moe/python/run_strike_e_qwen4_35b.py` (5810 lines — read targeted slices of structure/constants/stage evaluators/summary logic as needed)
- `studies/strike-e-qwen4-35b-moe/receipts/strike_e_summary.json` (118 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/hf_job_execution_metadata.json` (35 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/hf_job_e012_stdout.log` (184 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/hf_job_e3_stdout.log` (66 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/stage_e0_baseline.json` (501 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/stage_e1_usws_moe.json` (1544 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/stage_e2_quant_rem.json` (2303 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/stage_e3_schmitt_c3b.json` (1495 lines)
- `studies/strike-e-qwen4-35b-moe/receipts/stage_e3_schmitt_c3b_run1_partial.json` (1393 lines)

### Mandatory Audit Checklist

1. **Exact Numerical & Gate Fidelity (all 14 preregistered gates)**
   - Cross-check EVERY single table cell, number, ratio, percentage, delta, layer count, and gate verdict in `STUDY.md` against `preregistration.json`, `receipts/strike_e_summary.json`, all stage receipt JSONs (`stage_e0_baseline.json`, `stage_e1_usws_moe.json`, `stage_e2_quant_rem.json`, `stage_e3_schmitt_c3b.json`, `stage_e3_schmitt_c3b_run1_partial.json`), `hf_job_execution_metadata.json`, and both stdout logs (`hf_job_e012_stdout.log`, `hf_job_e3_stdout.log`).
   - Verify the overall 14-gate tally (`7 VERIFIED / 3 PARTIAL / 4 FALSIFIED`) against `preregistration.json` definitions and thresholds. Check for any post-hoc threshold shifts, rounding discrepancies, sign errors, denominator mismatches, cherry-picking, or misclassified verdicts.
   - Pay special attention to:
     - `E1`: `7/8160`, `40/40` layers Fiedler `0.8467 -> 0.7218` vs `0.6397` uniform, plus all other `E1` sub-gates and per-layer statistics.
     - `E2`: BF16 fold-back tax (`rel_frob` ~ `3e-8` -> `3.83%` router flips & `0.022557` KLD).
     - `E2b`: `0.096349` (`-10.49%` vs `C1e` `0.107644`, `12/12` OCR).
     - `E2c`: `REM(0.15)` `+0.0062` KLD / `-4.2%` DreamAmp / `-9.9%` AdvAmp & `REM(2.00)` cliff `0.5764`.
     - `E2d`: 3-bit RTN `WT-NREM` `0.4408` vs `0.2992`.
     - `E3`: Schmitt-MultiBand (`12/12` OCR, `0/12` FPR, `3/3` static latched, `-93.75%` chatter, and honest `E3b` white-box PGD `1/2` bypass), plus provenance and reconciliation with `stage_e3_schmitt_c3b_run1_partial.json` and `hf_job_e3_stdout.log`.
   - Check every single remaining number and table cell in `STUDY.md` (including timing, hardware, metadata, counts, and percentages) against the sealed receipts.

2. **Verifier & Mutation Rigor**
   - Audit `SHA256SUMS` (all 15 listed files, coverage vs directory contents) and `check.sh` (3-mode isolated parity `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts, zero bytecode artifacts).
   - Audit `python/verify_strike_e_receipts.py` thoroughly: does it independently recompute statistics and gate verdicts from the primary stage receipts (`stage_e0..e3`) rather than merely copying `strike_e_summary.json`? Look for tautologies, overly loose tolerances, dead branches, bare `assert` statements, unchecked claims, or logic flaws.
   - Audit `python/test_mutants.py`: inspect all 20 mutants (14 receipt tamper + 6 AST logic mutants). Are the mutations genuine and non-vacuous? Are any critical verifier invariants left untested?
   - Inspect relevant sections of `python/run_strike_e_qwen4_35b.py` for bare asserts, formula consistency with `verify_strike_e_receipts.py`, or any hidden discrepancies.

3. **Hygiene, Scope & Technical Prose Audit**
   - Verify zero weight files, zero secret/credential strings, zero local filesystem paths (e.g., `[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`), zero internal project/workflow tracking IDs, and zero AI-assistant/tool attribution leaks across all files.
   - Evaluate `STUDY.md` prose for technical precision, directness, scrupulous honesty about falsified/partial results and limitations, consistent terminology, and absence of promotional filler or overstated claims.

### Required Output Format
Produce a concise, evidence-backed report with exact `file:line` references:
1. **VERDICT**: `PASS` | `PASS_WITH_NITS` | `FAIL`
2. **BLOCKERS**: list any correctness, numerical, verifier, or hygiene blockers (or `None`).
3. **NITS & OBSERVATIONS**: ranked list (`minor` / `info`) with exact `file:line` and concrete details.
4. **14-GATE FIDELITY MATRIX**: compact markdown table covering all 14 gates (`Gate`, `Prereg Criterion`, `Receipt Value`, `STUDY.md Value`, `Verifier Checked?`, `Status`).
5. **VERIFIER & MUTANT AUDIT SUMMARY**: concrete findings on `check.sh`, `SHA256SUMS`, `verify_strike_e_receipts.py`, `test_mutants.py`, and `run_strike_e_qwen4_35b.py`.
6. **HYGIENE & PROSE SUMMARY**: leak scan findings and prose quality assessment.
