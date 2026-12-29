# Finish `enuminous` Outbound PR Prep (Stage 2: MMP + `pr_body.md` + `PR_PREP_SUMMARY.md`)

All 4 Python repos under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/pr_prep/{Tortoise,EFMW-FULL,RSI,Rotation}/` ALREADY have `patch.diff` and `test_output.log` created. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Remaining Work (PREPARE & VERIFY ONLY — DO NOT PUSH OR OPEN PRs YET!)
1. **Verify the 4 existing patches & logs (`Tortoise`, `EFMW-FULL`, `RSI`, `Rotation`):**
   - Confirm each `patch.diff` is minimal, clean, free of strays/`__pycache__`/host paths, and its `test_output.log` shows a real before-patch FAIL and after-patch PASS.
2. **Finish `pr_prep/MMP/`:**
   - Generate clean `pr_prep/MMP/patch.diff` for `MMP001A.lean:145` adding `(f : X → Z)`.
   - Verify via Lean (`python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`) and capture before/after into `pr_prep/MMP/test_output.log`.
   - Record explicitly that `MMP` has no `LICENSE` file (status `READY_FOR_ISSUE_OR_PR_PENDING_LICENSE` vs MIT repos).
3. **Check `LICENSE`, `CONTRIBUTING.md`, and live open PRs/issues** (`gh pr list -R enuminous/<repo>`, `gh issue list -R enuminous/<repo>`) for all 5 repos to confirm 0 overlapping/duplicate PRs.
4. **Write `pr_prep/<repo>/pr_body.md` for all 5 repos** (concise title on line 1, clear problem/repro/fix/test summary in Raz's voice; NO em dashes, NO host paths, NO usernames, NO internal IDs!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on EVERY `pr_body.md` — MUST exit `0` with `0` failures and `0` warnings!
5. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/PR_PREP_SUMMARY.md` (`<= 35 lines`):**
   - Include summary table: Repo | License / CONTRIBUTING | Open PR/Issue Check | `patch.diff` SHA-256 (12 hex) | Before -> After Test Result | `apros --dupes --strict` | Status.
