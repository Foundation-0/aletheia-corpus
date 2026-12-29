# Prepare & Verify Outbound PR Patches for `github.com/enuminous`

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md` (lines 55-75) and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
Existing shallow clones live in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/clones/`.

## Scope (PREPARE & VERIFY ONLY — DO NOT PUSH OR OPEN PRs YET!)
For each of these 5 verified bugs, read the repo's `LICENSE` and `CONTRIBUTING.md` (if present), inspect open PRs/issues (`gh pr list`, `gh issue list`) to verify ZERO duplicate/overlapping open PR or issue already exists, and create an isolated task-local working copy under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/pr_prep/<repo>/`:
1. **`enuminous/Tortoise`** (`tortoise.py:32` — target leakage guard): reject explicit target column membership in `feature_columns` before splitting; add both an alias-free normal-path regression test and a same-column negative test; run full `pytest` / unittest suite cleanly.
2. **`enuminous/EFMW-FULL`** (`src/EFMW` vs `tests/test_core.py:2` — Linux case-sensitive import repair): check `pyproject.toml`, package metadata, and all imports across the repo so editable install + wheel install + `pytest` pass cleanly from a fresh case-sensitive working directory without breaking documented API.
3. **`enuminous/RSI`** (`examples/frozen_demo/manifest.json:16` — stale manifest hash breaking `1/36` tests): inspect git log + `CONTRIBUTING.md` + test expectations so we make the minimal, cleanest fix (either preserving historical bundle or regenerating the pinned demo manifest as the test expects) and verify `36/36` tests pass + changed-source rejection still triggers!
4. **`enuminous/Rotation`** (`rotation/lab.py:132` — extreme finite-scale underflow `ZeroDivisionError` in `expansion_rate_squared`): fix scale-safe ratio computation without squaring underflowing/overflowing intermediates; test against exact high-precision (`Decimal`/`Fraction`) oracle across tiny (`1e-200`), normal, and huge (`1e200`) scales plus full existing test suite.
5. **`enuminous/MMP`** (`MMP001A.lean:145` — unbound `f` binder breaking pinned Lean 4.19 build): check license/README carefully; verify adding `(f : X → Z)` makes `lake build` pass cleanly (wrap any Lean build with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`) and check whether `MMP` has no license file (flag `ISSUE_OR_ASK_LICENSE` vs `READY_FOR_PR` honestly!).

## Deliverables under `pr_prep/`
For each repo `<repo>` that is ready:
- `pr_prep/<repo>/patch.diff` (minimal, clean `git diff`, zero unrelated edits, zero `.pyc`/`__pycache__`/strays)
- `pr_prep/<repo>/pr_body.md` (concise, crisp PR title + body in Raz's voice; run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every `pr_body.md` — MUST exit `0` with `0` failures, `0` warnings, `0` em dashes, `0` host paths, `0` usernames, `0` internal IDs!)
- `pr_prep/<repo>/test_output.log` (full before-patch FAIL and after-patch PASS test runs!)

Write a concise summary (`<= 35 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/PR_PREP_SUMMARY.md` with a table: Repo | License / CONTRIBUTING | Existing Open PR/Issue Check | Patch SHA-256 | Before -> After Test Result | `apros` 0/0 | Status (`READY_FOR_BLINDED_AUDIT` / `SKIP_OR_ISSUE`).
