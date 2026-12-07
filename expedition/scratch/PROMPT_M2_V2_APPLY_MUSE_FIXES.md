# Task: Extract M2-v2 Blinded Audit + Fix Reported Test/Report Mismatches + Emit Receipt (<=10 turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only, zero retraining, zero raw `/home/` paths, `WEIGHTS=0` & `ELF=0` in `expedition/`, do NOT edit shared ledgers yet.

## Steps (<= 10 turns — fast, surgical!)
1. Run ONE short Python script (`python3 -I -B`) parsing `scratch/M2_V2_BLIND_AUDIT_muse.log` (JSONL stream) to extract the complete final assistant audit message verbatim, saving it to `verification/reports/M2_V2_BLIND_AUDIT_SUMMARY.md` (normalizing any raw home paths to `$HOME`) and printing it to stdout.
2. Read `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json` (`18d05d962d88`).
3. Fix any schema/report/test mismatches identified in the audit (`test_vacuity_radar.py`, `STAGE_M2_REPORT.md` — NEVER weaken or fake any metric; if any kill gate genuinely failed or was partial, report it with 100% Law-3 honesty!).
4. Run ALL mechanical gates:
   - `test_build_vacuity_corpus.py` & `test_vacuity_radar.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` or system `python3`) — ALL PASS (`0` bare `assert`s)!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` — PASS!
   - `(cd $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar && sha256sum -c SHA256SUMS)` — ALL OK!
5. Write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Blinded audit verdict (`PASS | CONDITIONAL | FAIL`) + exact defects found/closed.
   - Exact 4-model held-out `test` table from `STAGE_M2_VERDICT.json` (`overall` macro-F1/AUROC, `obfuscated` recall/F1, **aligned `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, line Top-3 hit).
   - Promoted model params, INT8 MiB, CPU p50/p99 ms, INT8 agreement, honest `KG-1..KG-3`, `3x -I` + `audit-check` + `SHA256SUMS` results, and SHA-256s.
