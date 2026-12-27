# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed empirical and formal-verification study deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/pkg/`, set `TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/tmp` (create it first), and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4 TMPDIR=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/tmp`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures; claimed 36/36 OK).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Exact Replay:**
   - Verify `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json`.
   - Run `check_modes.py`, `replay.py`, and `verify_exact_oracle.py` across all 3 strict modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Confirm all runs exit `0`, produce 0 bytes stderr, reproduce all 10 CSVs (`drift.csv`, `heads.csv`, `integral.csv`, `outages.csv`, `pairs.csv`, `phase.csv`, `primary.csv`, `reserves.csv`, `routing.csv`, `thresholds.csv`) byte-identically across modes, and match `mode_checks.json` and `oracle_replay.txt`.
   - Inspect `study.py` for any test-set leakage, unfair budget asymmetry, or hidden tampering.
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file in `lean/` (including `lean/GridResilience/*.lean`, `lean/Transfer.lean`, `lean/Check.lean`) uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not rely solely on `Check.lean`!): parse every `theorem` declaration across `lean/GridResilience/*.lean` and `lean/Transfer.lean`, generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count (claimed 206 total including 24 transfer theorems), zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Statistical & Numerical Spot-Audit:**
   - Write a standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes from the raw CSVs (`drift.csv`, `heads.csv`, `integral.csv`, `outages.csv`, `pairs.csv`, `phase.csv`, `primary.csv`, `reserves.csv`, `routing.csv`, `thresholds.csv`) and checks against `FINDINGS.md` and `BRAESS_MOE_TRANSFER_REPORT.md`:
     - All 16 primary two-sided exact paired sign tests across 16 seeds and Holm-Bonferroni step-down adjusted p-values at alpha = 0.05 (verify exact tally: 14 rejected by Holm — 12 supported, 2 reversed — with unanimous signs, exact two-sided `p = 1/32768`, adjusted `p = 1/2048`, and 2 exact ties).
     - Routing & slot-limit headline numbers: selfish routing p99 `1.4498 -> 1.7958`, selfish & small balancing penalty each drop `16.43%`, pricing drops `0%` with p99 `1.5000`, hot softmax drops `0%`; at 600 tokens total loss `3 -> 14/5`, busiest worker crosses `11/10`, safe flow `11/5 -> 11/6`, pricing drops `8.28%` across central thermal batches, cap-aware drops `0%`.
     - Outage & failover headline numbers: full targeted reserve `100%` vs uniform `75.12%`; at `40%` extra slots admission control `89.61%` vs targeting `65.63%`; greedy detours black out in 2 rounds instead of 3.
     - Inhibitory heads & phase headline numbers: effective resistance classifies `384/384` signed couplings correctly vs `71` and `78` errors for two fixed norm limits; stable phase example misses numerical lock cutoff on `16/16` runs.
     - Online updates & integral feedback headline numbers: plain descent matches both clean limits in `320/320` cells; Heavy Ball fails `64/114` predicted passes; with noise, clipping raises passes `49 -> 114` and Adam to `126`; RMSProp passes `0` at shared step sizes; both undamped integral updates pass `40/80` cells and exact boundary case exceeds `1/2` on explicit step 6.
     - Confirm honest reporting of reversals/ties/limits and explicit `N0`/`N1` attribution with zero `N2` claims.
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file (`FINDINGS.md`, `README.md`, `BRAESS_MOE_TRANSFER_REPORT.md`). Require `0 failures, 0 warnings`.
7. **Post-Audit Cleanup & Source Integrity:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/` completely after saving your report.
   - Verify `sha256sum -c SHA256SUMS` inside the read-only source deliverable still passes `36/36 OK` untouched.

## Output Report
Write a concise, evidence-backed audit verdict (`<= 90 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/AUDIT_FLASH_VERDICT.md`

Start line 1 with `VERDICT: PASS` or `VERDICT: FAIL` (or `VERDICT: PASS_WITH_FIXES`), include a 7-row pass/fail summary table with exact counts/exit codes, list any defect with exact `file:line`, and finish with a 1-line ship recommendation.
