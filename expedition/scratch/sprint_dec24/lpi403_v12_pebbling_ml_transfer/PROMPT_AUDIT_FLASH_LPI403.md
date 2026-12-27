# Blinded Independent Verification Audit

You are an independent, adversarial verifier auditing a sealed empirical and formal-verification study deliverable. Do NOT modify any file inside the source deliverable directory.

## Source Deliverable (READ-ONLY)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/deliverable/`

## Isolated Working Snapshot
Use SSD directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi403_pebbling_ml/` (NEVER `/tmp`). Remove any stale copy first, copy the entire source deliverable into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi403_pebbling_ml/pkg/`, and run EVERY build, replay, and check strictly inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi403_pebbling_ml/pkg/`.

## Environment Constraints
- Export on every command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
- NEVER run `pkill`, `killall`, or `leanchecker --help`.
- Use system `python3` if pure stdlib; if scientific packages are imported, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.

## Required 7-Point Verification Checklist
1. **Pre-Audit Checksums & Cleanliness:**
   - Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi403_pebbling_ml/pkg/`, verify `sha256sum -c SHA256SUMS` (every line `OK`, zero failures; claimed 28/28 OK).
   - Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist in source or snapshot prior to building.
2. **Static Hygiene & Leak Scan:**
   - AST-scan every `.py` file: confirm total `ast.Assert` count = `0`.
   - Scan all files in `pkg/`: confirm zero absolute home paths (`/home/`), zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking codes (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero model/vendor/CLI names.
3. **3-Mode Python Parity & Exact Replay:**
   - Verify `PREREGISTRATION.sha256` matches `sha256sum PREREGISTRATION.json`.
   - Run `check_modes.py`, `replay.py`, and `verify_exact_oracle.py` across all 3 strict modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Confirm all runs exit `0`, produce 0 bytes stderr, reproduce all CSVs byte-identically across modes, and match `mode_checks.json` and `oracle_replay.txt`.
   - Inspect `study.py` for any test-set leakage, unfair budget asymmetry, or hidden tampering.
4. **Formal Verification (`Init`-only Lean 4, Fresh Kernel, Independent Axiom Audit):**
   - Confirm every `.lean` file uses `Init`-only imports (zero Mathlib, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`).
   - Run `bash lean/check.sh` once inside `pkg/` and verify exit code `0`, zero warnings, and fresh-kernel replay pass.
   - Write and run your OWN independent `#print axioms` audit script (do not rely solely on `Check.lean`!): parse every `theorem` declaration across `lean/*.lean`, generate an independent `.lean` file printing `#print axioms` for every declared theorem, run `lake env lean` on it, verify exact theorem count, zero missing, zero `sorryAx`, zero custom axioms (only subset of `{propext, Classical.choice, Quot.sound}`).
5. **Independent Zero-Shared-Code Statistical & Numerical Spot-Audit:**
   - Write a standalone stdlib Python script importing NOTHING from `pkg/` that independently recomputes from the raw CSVs (`activation.csv`, `drift.csv`, `drift_scan.csv`, `kv.csv`, `intervals.csv`, `optima.csv`, `paired.csv`, `primary.csv`, `schedules.csv`) and checks against `FINDINGS.md`:
     - All 23 primary two-sided exact paired sign tests and Holm-Bonferroni step-down adjusted p-values at alpha = 0.05 (verify exact tally: 7 wins, 9 losses, 2 exact ties, 5 unresolved; 16 of 23 passing Holm).
     - Backpropagation headline numbers: depth 8 / 4 slots -> divide 25 moves (50 evals) vs Bennett & uniform 27 moves (54 evals) vs `revolve` 18 evals; divide beats Bennett in 11/11 feasible cells and uniform in 7/7; 3,344 feasible gradient runs match reference; path erasure count misses first acceptable reset count in 318/480 comparisons; depth 64 / 5 slots 6 resets vs 7 resets split 9 to 7.
     - KV cache headline numbers: periodic replay 287,552 bytes/batch vs divide 746,432 (both under 6,144-byte cap); divide vs 4-bit hard retrieval wins 4/16; soft attention wins 16/16 ample time and loses 16/16 tight time.
     - Refresh intervals headline numbers: predicted interval 5 minimizes measured cost on 0/16 activation, 0/16 KV, 2/16 inverse, and 16/16 ideal control.
     - Confirm honest reporting of negatives/losses and explicit N0 attribution (`revolve`, Bennett, RevNet, AM-GM) with zero N2 claims.
6. **External Prose Gate:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file (`FINDINGS.md`, `README.md`, `PEBBLING_ML_TRANSFER_REPORT.md`). Require `0 failures, 0 warnings`.
7. **Cleanup & Post-Audit Integrity:**
   - Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi403_pebbling_ml` completely (`rm -rf`).
   - Re-verify `sha256sum -c SHA256SUMS` inside the untouched source deliverable directory (all 28 lines `OK`, zero leftover build artifacts).

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/AUDIT_FLASH_VERDICT.md`

Start line 1 with `## VERDICT: PASS` or `## VERDICT: FAIL`, followed by a compact 7-row summary table, spot-audit numbers, and a `## Pre-ship fixes` section (`None.` if PASS, or exact file:line defects if FAIL).
