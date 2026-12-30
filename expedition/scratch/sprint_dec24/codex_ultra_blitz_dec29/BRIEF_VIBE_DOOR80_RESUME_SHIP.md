# Resume & Ship PR — `Foundation-0/physics0` (Many-Body Exact Rational Thermodynamic-Limit SDP Brackets)

The previous run ALREADY staged and committed `be8d381` on branch `feat/manybody-thermodynamic-exact-sdp-brackets` in `$HOME/.cache/pr_stage/physics0-door80/` AND created `$HOME/.cache/pr_stage/door80-PR-BODY.md` and `door80-PR-TITLE.md`!

Your job is strictly to finish verification cleanly and ship in <= 10 minutes:
1. **Verify Staged Commit (`be8d381` in `$HOME/.cache/pr_stage/physics0-door80/`):**
   - Check `git status` and `git show --stat be8d381` to confirm ONLY clean files under `studies/.../` are committed (0 `.lake/`, 0 `lake-manifest.json`, 0 `*.log`, 0 `__pycache__`, 0 internal report or critique filenames, 0 `Door 80` / `META-*` / `/home/<user>` / model names in `README.md` or `REPORT.md`). Fix & amend commit if any stray file or leak exists.
   - Check if `lean_receipt.txt` or `door80-verify-lean.sh` already passed on Lean 4.37.1; if Lean 4.37.1 `lake build && lake env leanchecker --fresh` was not yet logged on the committed `.lean` file, run it ONCE under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` in a copy outside the git tree (or delete `.lake/` and `lake-manifest.json` afterward so `git status` stays clean!).
   - Verify 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`) if not already recorded in `door80_manybody_thermodynamic_sdp/` or `door80-verify-python.sh` output, and confirm 0 bare `assert`s.
2. **Gate Prose (`apros`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly if needed and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the committed `README.md` AND `$HOME/.cache/pr_stage/door80-PR-BODY.md` until BOTH pass `0/0` (zero em dashes, zero `@`-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names). Ensure PR body ends with a crisp automated-posting disclosure line.
3. **Push & Open PR on `Foundation-0/physics0`:**
   - Run standalone `git push -u origin feat/manybody-thermodynamic-exact-sdp-brackets` and `gh pr create -R Foundation-0/physics0 --base main --head feat/manybody-thermodynamic-exact-sdp-brackets --title "$(cat ...)" --body-file "$HOME/.cache/pr_stage/door80-PR-BODY.md"`.
   - Verify live PR URL, `headRefOid`, and live PR body via `gh pr view`.
4. **Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door80_manybody_thermodynamic_sdp/PHYSICS0_DOOR80_PR_RECEIPT.md` with live PR URL, branch, commit SHA, files changed, Lean 4.37.1 receipt, 3x R4 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/physics0-door80`, `$HOME/.cache/pr_stage/door80-verify-clone`, and `door80-*` helper files in `$HOME/.cache/pr_stage/` after live verification.
