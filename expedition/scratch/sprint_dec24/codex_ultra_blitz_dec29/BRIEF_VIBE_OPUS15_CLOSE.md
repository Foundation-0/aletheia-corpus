# Closer: Finish `leanchecker --fresh`, Gate `apros 0/0`, and Ship `Foundation-0/physics0` PR for 4-Point Cuprate t-t'-U Hubbard

## Context
All four pure-`Init` Lean 4.37.1 cuprate Hubbard certificate modules (`TpM15`, `Tp0New`, `TpM14`, `TpP15`), the independent exact rational Python verifier, 5 `.json.gz` certificates, `R4.txt`, `checks/`, `dev/Axioms*.lean`, `dev/Neg*.lean`, `dev/check_controls.sh`, `README.md`, and `lean/README.md` are ALREADY built and staged at:
`$HOME/.cache/pr_stage/physics0_cuprate_ttprime/studies/cuprate-ttprime-hubbard-u8-n78/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE editing any prose or drafting the PR body.

## Exact Steps
1. **Run Remaining `leanchecker --fresh` + Controls (Under `lean.lock` + `MemoryMax=8G`):**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/OPUS15_LEAN_AND_PHYSICS0_SHIP_RECEIPT.md` and `lean/dev/check_controls.sh`.
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"` and `systemd-run --user --scope -p MemoryMax=8G` (NEVER run `leanchecker --help` or `--version`!), inside `$HOME/.cache/pr_stage/physics0_cuprate_ttprime/studies/cuprate-ttprime-hubbard-u8-n78/lean/`:
     * Run `lake env leanchecker --fresh Tp0New`, `lake env leanchecker --fresh TpM14`, `lake env leanchecker --fresh TpP15` (and re-run `TpM15` only if its `.olean` timestamp changed — `TpM15` already passed in 207s at 5.34 GB; verify all 4 `.olean`s exist and pass `leanchecker --fresh` with `rc=0`!), recording wall time and exit code for each.
     * Run `bash dev/check_controls.sh` to verify all 4 `Axioms*.lean` (zero extra axioms!) and all 4 `Neg*.lean` (negative controls rejected!).
     * Save the exact verification receipt to `studies/cuprate-ttprime-hubbard-u8-n78/lean/LEAN_RECEIPT.txt` (with ZERO `/home/<user>` paths!).
2. **Verify `3x R4` & `apros 0/0` Gate:**
   - Verify `studies/cuprate-ttprime-hubbard-u8-n78/R4.txt` exists and confirm `verify_cuprate_ttprime_hubbard.py` passes cleanly (or run `bash r4.sh` if fast; do NOT alter certified files).
   - Ensure ZERO `.lake/` artifacts, ZERO `__pycache__`, ZERO `/home/<user>` paths, and ZERO internal IDs (`OPUS-*`, `ASTRA-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`) appear anywhere in tracked study files.
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on BOTH `studies/cuprate-ttprime-hubbard-u8-n78/README.md` AND `studies/cuprate-ttprime-hubbard-u8-n78/lean/README.md` (`0 failure(s), 0 warning(s)`!). Fix any flagged lint/em-dash/tone issue while preserving Raz's voice and exact numbers.
3. **Commit, Push & Open `Foundation-0/physics0` PR:**
   - Check `git status` and branch in `$HOME/.cache/pr_stage/physics0_cuprate_ttprime`. Ensure `.gitignore` ignores `studies/cuprate-ttprime-hubbard-u8-n78/lean/.lake/` (do NOT commit `.lake` build artifacts!).
   - Create branch `feat/cuprate-ttprime-hubbard-u8-n78-exact-bounds` from latest `origin/main` (if not already on a clean feature branch), add `studies/cuprate-ttprime-hubbard-u8-n78/`, commit, and push to `origin`.
   - Draft the PR body (following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: concise, exact rational bounds for $t' \in \{-1/5, -1/4, +1/5, 0\}$, noting the `+0.008255` gain over `physics0#33` and `+0.011246` over Han `K=7` at $t'=0$, concavity & particle-hole corollaries, pure-`Init` Lean 4.37.1 `lake build` + `leanchecker --fresh` `RC=0` across all 4 modules, honest gap to variational backflow, zero em dashes, zero internal IDs, zero `@`-mentions, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Run `verify_apros_gate.py --dupes --strict` on the staged PR body (`0/0`!).
   - Open PR against `Foundation-0/physics0` (`main`) via `gh pr create --repo Foundation-0/physics0 ...`.
   - Re-fetch the live PR body via `gh pr view <num> --repo Foundation-0/physics0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live body (`0/0`!).
4. **Fresh-Clone Verification, Cleanup & Final Receipt:**
   - Fresh-clone the PR branch into `$HOME/.cache/pr_stage/verify_cuprate_fresh/`, confirm `verify_cuprate_ttprime_hubbard.py` passes cleanly (`python3 -I -B`) and zero `.lake` or host-path leaks exist, then delete BOTH `$HOME/.cache/pr_stage/verify_cuprate_fresh` and `$HOME/.cache/pr_stage/physics0_cuprate_ttprime`.
   - Overwrite `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus15_cuprate_ttprime_hubbard/OPUS15_LEAN_AND_PHYSICS0_SHIP_RECEIPT.md` (`<= 35` lines) with:
     * Live PR URL & number, branch, commit SHA, file count, total git size,
     * All 4 `leanchecker --fresh` RC=0 timings + `check_controls.sh` Axiom/Neg results,
     * `apros 0/0` verdicts (README, lean/README, staged PR body, live PR body),
     * Fresh-clone verification result.

## Resource Constraints
- `CUDA_VISIBLE_DEVICES=""` (CPU-only), `PYTHONDONTWRITEBYTECODE=1`.
- ALWAYS hold `flock "$HOME/.cache/aletheia-pools/lean.lock"` and `systemd-run --user --scope -p MemoryMax=8G` for every `leanchecker`/`lake` command.
