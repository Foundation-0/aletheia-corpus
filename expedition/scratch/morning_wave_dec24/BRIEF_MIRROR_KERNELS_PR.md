# Task: Audit & Ship `/tmp/wt_strike2b_ship` (`studies/packed-lop3/*`) as a Clean PR to `Moissanite-Labs/kernels`

The PI has explicitly approved mirroring `/tmp/wt_strike2b_ship` to `Moissanite-Labs/kernels`.

## Strict Rules
1. **MANDATORY:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if present) BEFORE writing or editing ANY external prose (`ROUTER.md`, commit message, PR title, PR body).
2. **External Hygiene (Zero Leaks / Zero Theater):**
   - ZERO secrets, ZERO `/home/<user>` paths, ZERO binary weights (`WEIGHTS=0`), ZERO internal IDs (`Strike *`, `Wave *`, `Round *`, `LPI-*`, `SOP-*`, `CS-*`, `K-0*`, `AUDIT-*`), ZERO model/CLI names in public files or PR body, ZERO em dashes (`—`).
   - Plain English first, evidence-led, honest scope/limitations.
3. **Inspect & Verify `/tmp/wt_strike2b_ship`:**
   - Check `gh pr list -R Moissanite-Labs/kernels --state all --limit 10` to confirm no duplicate PR for `packed-lop3` already exists.
   - Inspect all staged files in `/tmp/wt_strike2b_ship/studies/packed-lop3/` (`ROUTER.md`, `*.py`, `check.sh`, `pack_timer.cuh`, `receipts/*`).
   - Check if any file contains `[REDACTED_SECRET:unix_home_path]`, internal IDs, model names, or em dashes; scrub cleanly if found without altering verified math/code/numbers!
   - Run `python3 -I -B -m py_compile` on all `.py` files and validate all `receipts/*.json` parse cleanly with `json.load`. Do NOT run GPU workloads unless strictly needed and GPU-idle; rely on verified receipts and CPU checks.
   - Check `git -C /tmp/wt_strike2b_ship log -n 2` and `origin/main` to ensure clean rebase/ff against `Moissanite-Labs/kernels` `main`. Also check `siliconcordat/loom#13` and `#14` URLs so we can cross-reference them accurately in the PR body if relevant.
4. **Ship PR & Verify:**
   - Commit cleanly on `feat/packed-lop3-router`, push to `origin` (`Moissanite-Labs/kernels`), and open a clean `apros`-compliant PR via `gh pr create`.
   - Confirm `gh pr view <NUM> -R Moissanite-Labs/kernels --json url,state,mergeable,headRefOid,statusCheckRollup` shows `OPEN` and `MERGEABLE`.
5. **Cleanup ONLY After Confirmed Push + PR Open:**
   - Delete `/tmp/wt_strike2b_ship` cleanly (`rm -rf /tmp/wt_strike2b_ship`) and verify `[ ! -e /tmp/wt_strike2b_ship ]`.
6. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/KERNELS_MIRROR_RECEIPT.md` (`<= 25 lines`) with PR URL, commit SHA, audited file list, hygiene check result, CI status, and `/tmp/wt_strike2b_ship` deletion confirmation.
