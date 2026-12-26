# Task: Prepare Green-CI Commits for `Moissanite-Labs/quant#218` and `Moissanite-Labs/weft#556` (NO `git push`)

Do NOT touch any files owned by `LPI-354..356` (`cartography/`, `lossless_coverage_gate.py`, `portal_1337_dec25/`, `unlocks_1337_dec25/`, `phi_keystone/`).

1. **Fix `Moissanite-Labs/quant#218` (`feat/dory2-exact-parallel-rollback-and-wy`):**
   - Locate local clone of `Moissanite-Labs/quant` (check `~/Projects/expedition/repos/quant`, `~/Projects/quant`, `~/Projects/expedition/publish/quant`). Verify remote is `Moissanite-Labs/quant`.
   - Create isolated worktree `/tmp/quant_fix218_wt` checked out on `feat/dory2-exact-parallel-rollback-and-wy` (fetching origin branch first if needed; do NOT touch the primary repo working tree).
   - Run `python3 -I -B site/build_hub.py` and verify `python3 -I -B site/build_hub.py --check` exits 0!
   - Also run whatever `cpu-parity-and-hygiene` checks exist in `.github/workflows/` to verify `quant#218` passes cleanly locally.
   - Commit the refreshed `docs/data.json` (and any other file `site/build_hub.py` updates) with `git commit -s -m "chore(hub): refresh docs/data.json for Dory-2.0 Stage 2B PR"`. Do NOT push! Record exact new HEAD SHA.

2. **Fix `Moissanite-Labs/weft#556` (`feat/crystalspinor-v2-a3-causal-quant-fploss`):**
   - Locate local clone of `Moissanite-Labs/weft` (check `~/Projects/expedition/repos/weft` vs `~/Projects/weft`; verify remote is `Moissanite-Labs/weft`, NOT `siliconcordat/weft`!). If no local clone points to `Moissanite-Labs/weft`, clone `--depth=5 --branch feat/crystalspinor-v2-a3-causal-quant-fploss https://github.com/Moissanite-Labs/weft.git /tmp/weft_fix556_wt`.
   - Ensure the commit(s) unique to `feat/crystalspinor-v2-a3-causal-quant-fploss` vs `origin/main` ALL carry a `Signed-off-by:` trailer (`git log origin/main..HEAD --format='%h %s %b'`).
   - Run `git commit --amend -s --no-edit` (or `git rebase origin/main --signoff` if multiple commits exist) so every PR commit has `Signed-off-by:` and passes DCO. Do NOT push! Record exact new HEAD SHA.

3. **Fix the 2 minor receipt notes flagged by `kaizen-delta-22`:**
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DEC25_WAVE2_SEAL_RECEIPT.md`: correct the `aletheia-corpus#6` `NO push` text so it accurately reflects `b15dd1e01` pushed to `origin/corpus/sync-2026-12-24-clean`.
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WEFT_AND_E1_STEIN_RECEIPT.md`: note the superseded SHA (`790aef0490` -> `466c648c` -> new DCO-signed SHA).

4. **Write compact receipt (`<=25L`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CI_FIX_QUANT218_WEFT556_RECEIPT.md` with exact worktree paths, exact new SHAs, local test pass status, and exact standalone `git push` commands for coordinator (keep `/tmp/quant_fix218_wt` and `/tmp/weft_fix556_wt` intact until coordinator pushes and removes them).
