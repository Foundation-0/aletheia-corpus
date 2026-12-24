# Track 1 Final Fix, Dual-Kernel Replay, Live `riemann` CLI Submission & `Foundation-0/math0` PR

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/strike_b_zeta_delsarte/`
**EVERYTHING else is ALREADY built & staged by you in `live/` and `/tmp/wt_math0_zeta_record`!**
- `live/validate.py`, `live/send`, `live/watch`, `live/package`, `live/push`, `live/gate_public`, `live/summary.py`, `live/pr-title.txt`, `live/pr-body.md`, `live/metadata-pinned.json`, `SOP27_WHY_PEEL_RIEMANNZETA_RECORD.md` are ALL ready!

## Critical Diagnostic from `live/single.log` (SAVE 15 MINUTES!)
Look at the tail of `live/single.log`:
```
The `ring` tactic failed to close the goal. Use `ring_nf` to obtain a normal form.
```
**DO NOT debug `ring` by recompiling the 1 MB monolithic `Solution.lean`!**
1. Immediately inspect ALL errors in `live/single.log` (`grep -n -C 5 "error:" live/single.log`).
2. Fix the failing tactic(s) in `FourDetectors.lean` (or the small modular source file) and **compile ONLY the small module against the already-built `.olean` cache first** (takes seconds!) until it compiles with ZERO errors!
3. Once the modular proof builds cleanly with 0 errors, regenerate `Solution.lean` (`assemble.py`), update `candidate.json` / `live/metadata-pinned.json` if any SHA/hash changed, and run ONE clean full monolithic verification (`replay.sh single`, `fresh`, `export`, `nanoda`, `live/validate.py`) wrapped in `flock /tmp/aletheia_lean_build.lock`!
4. **Live Submission (`riemann` CLI):**
   - Check `[REDACTED_SECRET:unix_home_path]/.local/bin/riemann record --track simple-or-double` to confirm our verified fraction strictly beats the current live record.
   - Run dry-run (`live/send` or `riemann submit Solution.lean --metadata candidate.json --track simple-or-double --dry-run`), then live `--accept-license`, then `live/watch` / `riemann status ... --wait --log` (bound `--wait` to <= 3 min if server queues; capture exact job ID, status, and URL!).
5. **Ship `Foundation-0/math0` PR:**
   - Run `live/package` + `live/push` (or update staged files in `/tmp/wt_math0_zeta_record` if `Solution.lean` / `FourDetectors.lean` / `verification.json` changed), open PR on `Foundation-0/math0` via `gh pr create --repo Foundation-0/math0 --head feat/zeta-simple-or-double-record --base main --title "$(cat live/pr-title.txt)" --body-file live/pr-body.md`, and remove `/tmp/wt_math0_zeta_record` cleanly!
6. **Write `SUMMARY_TRACK1_SUBMIT.md` (STRICTLY <= 28 lines!):**
   - Exact live record before vs after, `riemann` CLI submission job ID / status / URL, dual-kernel (`leanchecker` + `nanoda`) receipt, key Why-Peel insight (why $x^3$ weight is `0`), and `Foundation-0/math0` PR URL.
