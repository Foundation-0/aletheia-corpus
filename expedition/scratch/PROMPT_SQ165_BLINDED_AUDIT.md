# Independent Read-Only Adversarial Audit

You are performing an independent, read-only adversarial audit of a research study and its verification suite in the current workspace. You have read-only file-reading access only (no shell or write tools).

## Workspace Inventory (11 Files)
Read ALL 11 files in full using parallel `read_file` calls (for `verify_sleep_part2_receipts.py`, issue 3 parallel slice reads: lines 1–500, 501–1000, and 1001–1400):
1. `.github/workflows/sleep-consolidation-part2-ci.yml` (45 lines)
2. `studies/sleep-consolidation-nanbeige43-part2/.gitignore` (5 lines)
3. `studies/sleep-consolidation-nanbeige43-part2/SHA256SUMS` (8 lines)
4. `studies/sleep-consolidation-nanbeige43-part2/STUDY.md` (127 lines)
5. `studies/sleep-consolidation-nanbeige43-part2/check.sh` (49 lines)
6. `studies/sleep-consolidation-nanbeige43-part2/preregistration.json` (193 lines)
7. `studies/sleep-consolidation-nanbeige43-part2/python/verify_sleep_part2_receipts.py` (1400 lines)
8. `studies/sleep-consolidation-nanbeige43-part2/receipts/hf_job_execution_metadata.json` (52 lines)
9. `studies/sleep-consolidation-nanbeige43-part2/receipts/hf_job_stdout.log` (95 lines)
10. `studies/sleep-consolidation-nanbeige43-part2/receipts/stage_p0_baseline.json` (331 lines)
11. `studies/sleep-consolidation-nanbeige43-part2/receipts/stage_p1a_p1b_log_receipt.json` (363 lines)

## Audit Objectives

### 1. Exact Mathematical & Numerical Fidelity
Cross-check every mathematical formula, inequality, percentage, and numerical table in `STUDY.md`, `preregistration.json`, `verify_sleep_part2_receipts.py`, and `receipts/stage_p1a_p1b_log_receipt.json` against the primary evidence (`receipts/hf_job_stdout.log` and `receipts/stage_p0_baseline.json`):
- The `WT-NREM` operator definition $W_{\mathrm{WT}} = W(I - (1-\gamma) a (H+aI)^{-1})$ (and check consistency with any algebraic reformulations or boundary cases).
- The AM–GM / spectral contraction bound (`<= 0.8173 <= 1.001` or exact per-config / per-layer values in the receipts).
- Gibbs / outlier elimination claim (`<= 1.4219` vs `2.2969`).
- Quantized RTN perplexity/loss results at `4-bit` (`-3.21%`) and `3-bit` (`-34.90%`) — recompute percentages directly from the verbatim stdout log and `stage_p0_baseline.json` to verify arithmetic, denominators, and signs.
- Optimal damping scaling claim $a^*(b) \sim 4^{-b}$ (`5.0x` shift between 4-bit and 3-bit) — check how well the empirical grid supports this claim and whether `STUDY.md` overstates or accurately qualifies it.
- Flag any numerical mismatch, rounding inaccuracy, transcription error, or unverified number.

### 2. Honest Disclosure of Caveats & Unrun Stages
Verify whether all adverse findings, regressions, and incomplete runs are disclosed accurately and without spin:
- `null_unif_aggr` outperforming `wt_aggr` in BF16 (verify exact values and how `STUDY.md` explains/frames it).
- `6/16 -> 5/16` prompt accuracy drop in 4-bit (verify exact counts, whether it is clearly reported in `STUDY.md`, receipts, and verifier).
- Stages `P1c`, `P2a`, `P2b`, and `P3` honestly marked `UNRUN` due to the ~28-minute execution timeout (verify no fabricated, extrapolated, or silently dropped numbers).
- Provenance of the GPU execution script: check whether the runner script hashed by `script_sha256` is included in this submission or omitted, and whether the study accurately discloses what is vs. is not verified locally.

### 3. Verifier, Mutation Suite & Packaging Rigor
Audit `python/verify_sleep_part2_receipts.py`, `check.sh`, `SHA256SUMS`, `.gitignore`, and `.github/workflows/sleep-consolidation-part2-ci.yml`:
- Verify the AST verification checks (`96`?) and tamper-mutation tests (`54`?): count them carefully from the source code, inspect whether any mutant or check is vacuous, tautological, or misses realistic tampering vectors (e.g., tampering with `STUDY.md` claims, `hf_job_stdout.log`, `preregistration.json`, or `stage_p1a_p1b_log_receipt.json`).
- Verify zero bare `assert` statements anywhere in `verify_sleep_part2_receipts.py` (must be safe under `python3 -I -O -B`).
- Verify `SHA256SUMS` coverage and check whether any sensitive or unverified files exist (zero model weight files, zero secrets/API keys/tokens, zero local machine home paths like `[REDACTED_SECRET:unix_home_path]` or `[REDACTED_SECRET:macos_users_path]`, zero internal tracking/process IDs).

### 4. Security & Static-Analysis Audit
Audit all Python, shell, and GitHub Actions workflow code for security or static-analysis issues:
- Clear-text logging of sensitive data (e.g., tokens, keys, credentials, billing/payment fields that static analyzers flag).
- Path traversal, symlink/file handling issues, ReDoS/regex issues, shell quoting/injection in `check.sh` or CI YAML.
- GitHub Actions security: `permissions:` least-privilege scoping, pinned action versions, untrusted input handling, trigger scoping.
- Note explicitly whether any GPU runner script is present in the workspace to audit.

## Output Format
Produce a concise, rigorous, evidence-backed audit report with:
1. **Verdict**: exactly one of `PASS`, `PASS_WITH_NITS`, or `FAIL`.
2. **Summary Table**: status of each of the 4 audit objectives.
3. **Numerical Verification Table**: every audited metric with claimed value vs. primary-source recomputed value and exact `file:line` citations.
4. **Findings**: categorized as `BLOCKER`, `NIT`, or `NOTE`, each with exact `file:line` citations and concrete rationale.
