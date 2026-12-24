# Task: Execute Option B — Complete `/tmp/wt_strike2b_ship` (`studies/packed-lop3/*`), Verify `check.sh` RC=0, Ship PR to `Moissanite-Labs/kernels`, & Clean Up

Your audit caught that `/tmp/wt_strike2b_ship` was missing `SHA256SUMS`, `receipts/tiled.json`, `receipts/post_tiled.json`, `receipts/tiled_trace.json`, `receipts/STAGE1_VERDICT.json`, and had untracked `receipts/width40/*`.
**Option B is AUTHORIZED — proceed directly to completion without pausing!**

## Exact Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory for all external prose — plain English, zero hype, zero em dashes `—`, zero internal IDs `Strike *`/`Wave *`/`LPI-*`/`SOP-*`/`K-0*`/`AUDIT-*`, zero model/CLI names, zero `/home/<user>` paths).
2. In `/tmp/wt_strike2b_ship/studies/packed-lop3/`:
   - Copy the missing byte-verified receipts (`tiled.json`, `post_tiled.json`, `tiled_trace.json`, `STAGE1_VERDICT.json`, and ensure `width40/*` are tracked) from the original scratch directory.
   - Audit EVERY newly added file for zero `/home` paths, zero secrets, zero internal IDs, zero model/CLI names, zero binary weights (`WEIGHTS=0`).
   - Generate `studies/packed-lop3/SHA256SUMS` covering the study files as expected by `check.sh` line 4 (check `check.sh` carefully for relative paths so `sha256sum -c SHA256SUMS` passes from inside `studies/packed-lop3/`!).
   - Run `check.sh` (or every CPU check in `check.sh` including `sha256sum -c SHA256SUMS` and `score.py`) and confirm **RC=0** cleanly! (Do NOT run GPU benchmarks; rely on verified receipts and CPU checks.)
   - Ensure `ROUTER.md` is `apros`-clean and honestly documents that exact algebraic/oracle checks PASS while the pack-charged end-to-end speed gate and training gate honestly FAIL (so readers see both what works and the exact packing bottleneck).
3. Commit cleanly on branch `feat/packed-lop3-router`, push to `origin` (`Moissanite-Labs/kernels`), and open a clean `apros`-compliant PR via `gh pr create` (honestly noting the exact/oracle pass + pack-charged speed/training negative result, and linking `https://github.com/siliconcordat/loom/pull/13` and `https://github.com/siliconcordat/loom/pull/14` as the persistent bit-packed follow-ups that eliminate per-call repacking overhead).
4. Verify `gh pr view <NUM> -R Moissanite-Labs/kernels --json url,state,mergeable,headRefOid,statusCheckRollup` shows `OPEN` and `MERGEABLE`.
5. ONLY AFTER push + PR creation succeeds, delete `/tmp/wt_strike2b_ship` (`rm -rf /tmp/wt_strike2b_ship`) and verify `[ ! -e /tmp/wt_strike2b_ship ]`.
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/KERNELS_MIRROR_RECEIPT.md` (`<= 25 lines`) with PR URL, commit SHA, `check.sh` RC=0 proof, hygiene check pass, CI status, and `/tmp/wt_strike2b_ship` deletion confirmation.
