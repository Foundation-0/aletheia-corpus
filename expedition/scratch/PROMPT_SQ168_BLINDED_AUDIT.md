You are conducting an independent, adversarial, read-only technical audit of a pull request snapshot for `studies/sleep-consolidation-nanbeige43-part2b/` (plus `.github/workflows/sleep-consolidation-part2b-ci.yml`).

OPERATING CONSTRAINTS:
- You have ONLY the `read_file` tool (no shell, no writes). Do not attempt bash or write calls.
- Batch multiple `read_file` calls in parallel on every turn to conserve turns and stay well within your time and turn budget.
- For large files, inspect structure and relevant sections using `offset` and `limit` chunks in parallel rather than dumping everything sequentially.
- Be strictly adversarial and evidence-driven. Every pass, nit, or blocker must cite exact relative file paths, line numbers, keys, and numbers observed directly in the files.

WORKSPACE FILE INVENTORY (all paths relative to workspace root, with line counts):
- `.github/workflows/sleep-consolidation-part2b-ci.yml` (45 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/STUDY.md` (146 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/preregistration.json` (112 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/SHA256SUMS` (15 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/check.sh` (54 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/.gitignore` (5 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/python/verify_sleep_part2b_receipts.py` (798 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/python/test_mutants.py` (532 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/python/run_sleep_part2b.py` (4820 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/hf_job_execution_metadata.json` (143 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/hf_job_stage1_stdout.log` (117 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/hf_job_stage2_stdout.log` (107 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/stage_p0_parity.json` (306 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/stage_p1c_pcwsc_uncapped.json` (1360 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/stage_p1c_uncapped_rtn.json` (3547 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/stage_p2_rem_ladder.json` (2890 lines)
- `studies/sleep-consolidation-nanbeige43-part2b/receipts/stage_p3_braid.json` (4505 lines)

AUDIT OBJECTIVES (cover all four thoroughly):

1. Exact Numerical, Statistical & Gate Fidelity
   Cross-check every table, number, ratio, percentage, confidence/variance metric, and gate verdict in `STUDY.md` and `preregistration.json` against the sealed JSON receipts (`stage_p0_parity.json`, `stage_p1c_uncapped_rtn.json`, `stage_p1c_pcwsc_uncapped.json`, `stage_p2_rem_ladder.json`, `stage_p3_braid.json`, `hf_job_execution_metadata.json`) and stdout logs (`hf_job_stage1_stdout.log`, `hf_job_stage2_stdout.log`).
   Specifically verify all 9 preregistered gates plus the emergent finding:
   - 4 VERIFIED: `P0_parity`, `P2a_therapeutic_window`, `P2b_live_overdose_cliff` (verify the `11.01x` KLD ratio and `-46.1% -> +363.5%` AdvAmp sign-flip from raw receipt fields), `zero_drift`.
   - 2 PARTIAL: `P1b_uncapped_3b` / `P1b_uncapped_3b_vs_hard_shy`, `torpor_freeze` / `torpor_freeze_anti_example`.
   - 3 FALSIFIED: `P1c_4b_pcwsc_drq`, `P1c_3b_pcwsc_drq`, `P3_braid`.
   - Emergent condition: `rem_only(0.30) + 4b PC-WSC+DRQ` (verify `+0.00281` KLD, `-10.0%` DreamAmp, `-3.6%` AdvAmp directly from `stage_p3_braid.json` and check whether it is properly framed as exploratory/emergent rather than preregistered).
   Check for any rounding drift, sign error, selective reporting, p-hacking/post-hoc gate moving, or discrepancy between `preregistration.json`, `verify_sleep_part2b_receipts.py`, and `STUDY.md`.

2. Verifier, Mutation Suite & Packaging Rigor
   Audit `verify_sleep_part2b_receipts.py`, `test_mutants.py`, `check.sh`, `SHA256SUMS`, and `.gitignore`:
   - Inspect whether the `23` receipt tamper fixtures and `215` AST mutation kills are genuine, non-vacuous, and actually exercise the verification logic (look for dead checks, tautologies, swallowed exceptions, unchecked fields, or hardcoded bypasses).
   - Confirm zero bare `assert` statements across all Python scripts (`verify_sleep_part2b_receipts.py`, `test_mutants.py`, `run_sleep_part2b.py`).
   - Confirm `SHA256SUMS` covers all 15 study files accurately and check whether any study artifacts are missing or unhashed.
   - Confirm zero model weight files or binary blobs are committed.
   - Check `verify_sleep_part2b_receipts.py` neutrality/leak checks and independently verify across the files that there are zero secrets, tokens, absolute local home paths, internal workflow/tracking codes, or assistant/vendor names leaked.

3. Security, Static-Analysis (CodeQL-style) & Operational Risks
   Inspect `run_sleep_part2b.py`, `verify_sleep_part2b_receipts.py`, `test_mutants.py`, `check.sh`, and `.github/workflows/sleep-consolidation-part2b-ci.yml` for:
   - Unsafe deserialization (`pickle`, `torch.load` without `weights_only`, `eval`/`exec`, unsafe YAML).
   - Remote code execution risks (e.g., `trust_remote_code`, unpinned remote downloads/revisions, unvalidated CLI/path inputs, path traversal, symlink issues).
   - Shell injection, unquoted variables, temp-file/permission races, subprocess hygiene.
   - CI workflow security (pinned action SHAs, least-privilege `permissions`, `persist-credentials: false`, clean-tree enforcement).
   - Edge cases in `run_sleep_part2b.py` (e.g., silent NaN/Inf handling, division by zero, weight restoration drift, reproducibility/seeding bugs, memory cleanup).

4. Scientific Prose & Presentation Audit (`STUDY.md`)
   Assess `STUDY.md` for clarity, technical exactness, honesty on negative/partial outcomes, appropriate scoping of exploratory findings, absence of generic marketing/boilerplate phrasing, and self-contained readability.

REQUIRED OUTPUT FORMAT:
Provide a structured audit report containing:
1. **Overall Verdict**: `PASS`, `PASS WITH NITS`, or `BLOCK` (with concise rationale).
2. **Gate-by-Gate Verification Table**: All 9 preregistered gates + emergent finding, showing claimed values in `STUDY.md`, exact raw values from sealed receipts, recomputed ratios/deltas, and `MATCH` / `MISMATCH`.
3. **Verifier & Mutation Rigor Assessment**: Findings on `verify_sleep_part2b_receipts.py`, `test_mutants.py`, `check.sh`, `SHA256SUMS`, zero bare asserts, and leak/hygiene scan.
4. **Security & Static-Analysis Findings**: Specific checks across `run_sleep_part2b.py`, verifier/mutant scripts, `check.sh`, and CI workflow.
5. **Prose & Framing Findings (`STUDY.md`)**: Concrete assessment with line references.
6. **Blockers** (explicit list, or `None`).
7. **Nits / Non-Blocking Suggestions** (explicit list with exact file:line citations).
