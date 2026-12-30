# Final 10-Min Closer: Finish `TpM14` & `TpP15` `leanchecker --fresh` + `check_controls.sh` and Ship `Foundation-0/physics0` PR

## CRITICAL — DO NOT REBUILD!
Inside `$HOME/.cache/pr_stage/physics0_cuprate_ttprime/studies/cuprate-ttprime-hubbard-u8-n78/lean/`:
- **ALL FOUR `.olean` files are ALREADY built cleanly (`rc=0`):**
  * `TpM15.olean` (`build_TpM15 rc=0`), `Tp0New.olean` (`build_Tp0New rc=0`), `TpM14.olean` (`build_TpM14 rc=0`), `TpP15.olean` (`build_TpP15 rc=0`).
- **`TpM15` AND `Tp0New` ALREADY PASSED `leanchecker --fresh` (`rc=0`)** (logged in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/lean_pipeline_output.txt`: `check_TpM15 rc=0 wall=188s`, `check_Tp0New rc=0 wall=230s`).
- **DO NOT run `lake build` and DO NOT re-run `TpM15` or `Tp0New` `leanchecker`!**

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before checking/editing `README.md` or `pr_body.md`.

## Exact Steps (~10 minutes total)
1. **Run ONLY `TpM14`, `TpP15`, and `check_controls.sh` under `flock lean.lock` + `MemoryMax=8G`:**
   - Execute inside `$HOME/.cache/pr_stage/physics0_cuprate_ttprime/studies/cuprate-ttprime-hubbard-u8-n78/lean/`:
     ```bash
     flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c '
       set -euo pipefail
       systemd-run --user --scope -p MemoryMax=8G lake env leanchecker --fresh TpM14
       systemd-run --user --scope -p MemoryMax=8G lake env leanchecker --fresh TpP15
       systemd-run --user --scope -p MemoryMax=8G bash dev/check_controls.sh
     '
     ```
   - Record wall times and exit codes for all 4 builds, all 4 `leanchecker --fresh` runs (combining `TpM15` 188s and `Tp0New` 230s from `lean_pipeline_output.txt` with fresh `TpM14` and `TpP15`), and `dev/check_controls.sh` (all 4 `Axioms*` zero-extra-axioms + all 4 `Neg*` negative controls rejected!) into `studies/cuprate-ttprime-hubbard-u8-n78/lean/LEAN_RECEIPT.txt` (ZERO `/home/<user>` paths!).
2. **Gate `apros 0/0` & Clean Staging:**
   - Verify `.gitignore` in `$HOME/.cache/pr_stage/physics0_cuprate_ttprime` excludes `studies/cuprate-ttprime-hubbard-u8-n78/lean/.lake/` (ZERO `.lake/` build files committed, ZERO `__pycache__`, ZERO `/home/<user>` paths, ZERO internal IDs!).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on:
     * `studies/cuprate-ttprime-hubbard-u8-n78/README.md`
     * `studies/cuprate-ttprime-hubbard-u8-n78/lean/README.md`
     * `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/pr_body.md` (already drafted — verify/polish to `0 failure(s), 0 warning(s)` and make sure it ends with `Posted via an automated research workflow on behalf of ahrazzle.` and mentions all 4 `leanchecker --fresh` RC=0 + `check_controls.sh`!).
3. **Commit, Push & Open `Foundation-0/physics0` PR:**
   - Create branch `feat/cuprate-ttprime-hubbard-u8-n78-exact-bounds` from `origin/main` (if not already on it), stage `studies/cuprate-ttprime-hubbard-u8-n78/`, commit cleanly, push to `origin`.
   - Open PR on `Foundation-0/physics0` via `gh pr create --repo Foundation-0/physics0 --base main --head feat/cuprate-ttprime-hubbard-u8-n78-exact-bounds --title "Add Lean-certified exact lower bounds for doped 2D t-t'-U Hubbard (U=8, n=7/8)" --body-file "$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/pr_body.md"`.
   - Re-fetch live PR body (`gh pr view <num> --repo Foundation-0/physics0 --json body --jq .body`) and verify `verify_apros_gate.py --dupes --strict` returns `0 failure(s), 0 warning(s)`.
4. **Fresh-Clone Check, Cleanup & Final Receipt:**
   - Fresh-clone the PR branch into `$HOME/.cache/pr_stage/verify_cuprate_fresh/`, confirm zero `.lake/` files, zero `/home/<user>` paths, and run `python3 -I -B verify_cuprate_ttprime_hubbard.py` (`rc=0`).
   - Delete `$HOME/.cache/pr_stage/verify_cuprate_fresh` and `$HOME/.cache/pr_stage/physics0_cuprate_ttprime`.
   - Overwrite `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/OPUS15_LEAN_AND_PHYSICS0_SHIP_RECEIPT.md` (`<= 35` lines) with: live PR URL & number, branch, commit SHA, git file count & size, all 4 `leanchecker --fresh` RC=0 + `check_controls.sh` results, `apros 0/0` verdicts, and fresh-clone result.

## Resource Constraints
- `CUDA_VISIBLE_DEVICES=""` (CPU-only), `PYTHONDONTWRITEBYTECODE=1`. NEVER run `leanchecker --help` or `--version`.
