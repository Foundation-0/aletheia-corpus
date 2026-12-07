Task: Implement SOP-23 / CS-32 (Mandatory Reciprocal Upstream Contribution / Upstream Reciprocity Gap) cleanly in the already-cloned repository at `$HOME/.cache/f0-pr-aletheia-sop23` (already on branch `feat/sop23-cs32-reciprocal-upstream`).

Strict Scope & Hygiene:
- Do NOT touch any other directory outside `$HOME/.cache/f0-pr-aletheia-sop23` (except writing your concise receipt to `$HOME/Projects/expedition/scratch/EXT_SOP23_PR_RECEIPT.md`).
- ZERO raw unix home paths, ZERO internal track IDs (`Track S*`, `EXP-*`), ZERO model/vendor/CLI names in any repo file.
- Match the exact style of existing `CS-29`/`CS-30`/`CS-31` and `SOP-20`/`SOP-21`/`SOP-22` across `Foundation-0/aletheia` (`aletheia/`, `docs/`, `AGENTS.md`, `tests/`, etc.).

Steps:
1. Inspect `aletheia/` and `tests/` via `rg "CS-31|CS-30|SOP-22"` to see every file that defines/tests CS patterns and SOPs.
2. Add **`SOP-23` / `CS-32`** (`Mandatory Reciprocal Upstream Contribution` / `Upstream Reciprocity Gap`): whenever excavating an originating public repository yields verified findings, bug/stub/vacuity catches, strengthened proofs, or compatible extensions, contribute them back to the originating public repository (PR or constructive issue matching its `CONTRIBUTING.md`, style, and license) after verifying `isPrivate == false`, independent verification `PASS`, Law-4 attribution/scope, and zero internal IDs, host paths, or secrets.
3. Add matching unit test(s) for `CS-32` in `tests/` matching the style of `CS-31` tests.
4. Run the full test suite under `3x -I` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B -m unittest ...`, `python3 -I -O -B ...`, `python3 -I -B -W error ...` or `pytest` per the repo's CI workflow in `.github/workflows/`), ensuring 100% pass with 0 warnings and 0 `__pycache__` residue.
5. Run `git diff --check` and grep the diff for raw home paths or internal IDs (must be 0).
6. Stage and commit locally with `git commit -s` (`Signed-off-by:`). Do NOT run `git push` or `gh pr create` (handled separately).
7. Write a concise receipt (<=25 lines) to `$HOME/Projects/expedition/scratch/EXT_SOP23_PR_RECEIPT.md` with branch name, commit SHA, files changed, test results, and clean PR title & body.
