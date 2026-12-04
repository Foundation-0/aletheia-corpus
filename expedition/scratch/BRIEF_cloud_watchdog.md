# Mission: Fast 30-Second Read-Only Cloud & Wave-2 Worker Watchdog

Inspect live status of our two Wave-2 GPU cloud workers (`modal-ufo-steelman`, `brev-poly-blackwell`, both started ~`00:55 CST`) and verify no runaway/orphaned cloud instances exist:

1. Run `brev ls 2>&1 | cut -c1-160 | head -n 20` (READ-ONLY — do NOT delete any active instance!).
2. Run `modal container list 2>&1 | cut -c1-160 | head -n 20` (READ-ONLY — do NOT stop any active container!).
3. Check newest files (`ls -lt` `head -n 10`) in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/ufo_gauge_rank_steelman/`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120/`
4. Check swarm live state of `modal-ufo-steelman` and `brev-poly-blackwell` (read active `members.json` via `jq` or `read_board` — bounded `<=10L`) and check `ps` for any local python/brev/modal processes (`pgrep -fa "modal|brev|ufo|sm120" | cut -c1-160 | head -n 10`).

## Hard Rules
- **STRICTLY READ-ONLY** (do NOT kill processes, do NOT delete Brev instances, do NOT edit files!).
- Finish in `<30s` and `<20K` context.

## Handoff
Call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, exact `brev ls` / `modal container list` state, worker states, newest study file mtimes, and whether any cloud instance looks orphaned/stuck) AND `swarm_wait` in the same turn.
