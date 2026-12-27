# Independent Cross-Family Adversarial Audit — Blind-Primitive ML Update-Rule Search (1-Bit Local Learning)

You are an independent cross-family ML, statistical, and formal-verification auditor.
Audit the sealed deliverable directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_ml_anti_prior_search/deliverable/`

## Verification Checklist (Execute Directly — Zero Trust of Prior Claims)
1. **Integrity & Checksums:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and report exact pass/fail count.
2. **Code Hygiene & 3-Mode Python Parity:**
   - Scan `verify_exact_q.py`, `check_lean.py`, `run_all.py`, and `src/*.py` for bare `assert` statements (must be 0; flag any bare assert as a `BLOCKER`).
   - Run `verify_exact_q.py` under all three interpreter modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`
     confirming exit 0, exact integer trajectory agreement, and byte-identical output.
3. **Lean 4 Fresh Kernel Replay (`lean/AntiPriorMLRule.lean`):**
   - Inspect `lean/AntiPriorMLRule.lean` for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or vacuous theorems.
   - Run `python3 -I -B check_lean.py` (and direct `lean` + `$HOME/.local/bin/leanchecker --fresh` if applicable) and confirm all 25 theorems pass with standard axioms only.
4. **Statistical & Experimental Integrity Audit (`results.json`, `src/benchmark.py`):**
   - Independently recompute the 6 one-sided exact binomial sign tests + Holm-Bonferroni corrections directly from `results.json` (in a small `/tmp` script, deleted before exit) and verify every single number in `FINDINGS.md` (`14,982/16,384 = 91.44%`, W/T/L counts, Holm p-values `0.000681`, `0.02228`, `0.00154`, `0.03386`, `0.52577`, `0.52577`).
   - Inspect `src/benchmark.py` for any data leakage between calibration seeds and held-out seeds `2001..2064`, parameter-count fairness (`133` params, `768` presentations), and confirm negative controls (random programs `49.74%`, scrambled signs `52.61%`, permuted writes `50.08%`) behave honestly.
   - Verify Law-4 honesty: confirm the report does NOT hide that ungated SGD (`92.16%`) slightly beat Rank 3 (`91.44%`), that master weights are required, or that parity/direct-1bit/drop suites failed.
5. **External Hygiene & `apros` Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `METHODS.md`, `PROTOCOL.md`, `CONFIRMATION.md`, `REPRODUCE.md`, and `WHY_PEEL_AND_THEOREMS.md`.
   - Grep the entire `deliverable/` tree for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, or em-dashes (`\u2014`).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_ml_anti_prior_search/AUDIT_FLASH_VERDICT.md`
with top-line verdict (`PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`), check table, exact statistical recomputation table, and exact pre-ship remediation list if any.
