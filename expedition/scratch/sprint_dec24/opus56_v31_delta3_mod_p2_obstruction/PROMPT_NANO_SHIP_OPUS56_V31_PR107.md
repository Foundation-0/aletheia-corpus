# NANO SHIP PR #107 — Ship OPUS56_V31 (`Delta3Lifting`) to `Foundation-0/math0`

Ship the audited deliverable `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/deliverable` cleanly into `Foundation-0/math0` under `studies/delta3-mod-p2-lifting-strassen-obstruction/` as a Draft PR and verify **100% CI + CodeQL GREEN**.

**Receipt path (required):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/NANO_SHIP_OPUS56_V31_PR107_RECEIPT.md`

---

## Step-by-Step Checklist
1. **Fresh shallow clone:** Clone `https://github.com/Foundation-0/math0.git` into `/tmp/ship_math0_pr107` (remove any pre-existing `/tmp/ship_math0_pr107` first). Create branch `feat/delta3-mod-p2-lifting-strassen-obstruction` from `origin/main`.
2. **Inspect repo CI rules:** Quickly check `.github/workflows/` in `/tmp/ship_math0_pr107` to see exact Lean/Python/hygiene checks (in particular, check if CI uses substring grep for `admit` vs word-boundary grep — `Strassen.lean:6` has the English prose word "admits").
3. **Copy deliverable:** Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/deliverable/` to `/tmp/ship_math0_pr107/studies/delta3-mod-p2-lifting-strassen-obstruction/`.
   - Ensure there is NO `.lake/`, NO `__pycache__/`, NO `*.pyc`, NO binaries.
   - Ensure a study-local `.gitignore` (`/.lake/`, `/__pycache__/`, `*.pyc`) exists inside `studies/delta3-mod-p2-lifting-strassen-obstruction/` (if added or if `Strassen.lean:6` prose "admits" must be reworded to "allows" for a substring CI check, re-verify `lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta3Lifting`, delete `.lake/`, and regenerate `SHA256SUMS` covering 100% of files except `SHA256SUMS` itself!).
   - Run `sha256sum -c SHA256SUMS` (100% OK, exit 0) inside the study directory.
4. **Local pre-push checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`):**
   - Check 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `verify_delta3.py`), 0 bare `assert`s via AST check.
   - Hygiene grep across all copied files: 0 internal IDs (`OPUS56`, `V31`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), 0 `/home/` host paths, 0 model/agent/vendor names, 0 secrets.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/delta3-mod-p2-lifting-strassen-obstruction/README.md --dupes --strict` -> MUST be `0/0` PASS.
5. **Commit cleanly:**
   - Stage with `git add` (and `git add -f` any `.log`/`.txt` listed in `SHA256SUMS` if root `.gitignore` ignores them; verify `git ls-files` matches 100% of `SHA256SUMS` + `SHA256SUMS` itself!).
   - Commit with author and committer `shahid arifuddin <shahid@askaconsult.com>`, **ZERO** `Co-Authored-By` trailers, clean technical commit message (no internal IDs, no em dashes).
6. **Draft `apros`-compliant PR body & push:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if needed) so PR prose matches Raz's direct, causally dense technical style, British/neutral spelling, **ZERO em dashes (`—`)**, **ZERO internal IDs**, **ZERO agent/model/vendor names**, once-per-thread footer only if appropriate (no meta fluff).
   - Write PR body to `/tmp/pr107_body.md` and verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr107_body.md --dupes --strict` -> MUST be `0/0` PASS before posting!
   - Push branch `feat/delta3-mod-p2-lifting-strassen-obstruction` and open a **Draft PR** (`gh pr create --draft`) against `main` in `Foundation-0/math0`.
   - Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr107_live.md` and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr107_live.md --dupes --strict` -> MUST be `0/0` PASS!
7. **Watch CI + CodeQL until 100% GREEN:**
   - Poll `gh pr checks <num> --repo Foundation-0/math0` until all checks finish (no pending). If any check fails, diagnose and fix cleanly on the branch (re-verifying `SHA256SUMS` and `apros`) until 100% PASS!
8. **Cleanup & Receipt:**
   - Delete `/tmp/ship_math0_pr107`, `/tmp/pr107_body.md`, `/tmp/pr107_live.md`.
   - Write concise receipt (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/NANO_SHIP_OPUS56_V31_PR107_RECEIPT.md` with PR URL, PR number, branch, commit SHA, author/committer, `SHA256SUMS` count/hash, `apros` 0/0 pre-post & live read-back, exact CI + CodeQL table, and `Status: SHIPPED_100PCT_GREEN`.
