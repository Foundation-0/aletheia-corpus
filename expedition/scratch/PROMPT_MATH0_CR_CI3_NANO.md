Fix the 3 open `Foundation-0/math0` PRs that currently have FAILING CI (`#277`, `#271`, `#197`) so every single one passes CI and addresses its `CHANGES_REQUESTED` review completely!

Work in `$HOME/Projects/expedition/scratch/pr_stage/math0_cr_active6/repo` (already cloned from `Foundation-0/math0`; run `git checkout -- . && git clean -fd` before switching to each branch!).

CRITICAL SPEED RULE: For EACH PR (`#277`, `#271`, `#197`), FIRST fetch the exact failed GitHub Actions log AND latest review BEFORE running any local build:
- `gh pr checks <N> --repo Foundation-0/math0`
- `gh run view <run_id> --repo Foundation-0/math0 --log-failed | tail -n 100`
- `gh api repos/Foundation-0/math0/pulls/<N>/reviews --paginate`
- `gh api repos/Foundation-0/math0/issues/<N>/comments --paginate`
NEVER run an unbounded Mathlib-from-scratch `lake build` without checking `lakefile.toml`/`lakefile.lean` first (if a study depends on Mathlib, run `lake exe cache get` before `lake build`, or verify if the failure is a fast workflow/manifest/SHA256SUMS/Pure-`Init` error!).

For each PR (`#277`, `#271`, `#197`):
1. Diagnose the exact CI failure + any unaddressed review items.
2. Apply the real, honest fix (zero `sorry`/axioms/`native_decide`/bare `assert`s/internal IDs/`[REDACTED_SECRET:unix_home_path]`; never disable checks; regenerate `SHA256SUMS`/`manifest.json` cleanly if present).
3. Verify locally (`lake build` + `lake env leanchecker` on Pure-`Init` studies; 3× R4 Python on `.py` verifiers).
4. Commit with BOTH `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`. Push cleanly (`git push origin <branch>`, NO force-push).
5. Post a concise PR comment listing the CI/review fix + new SHA, and re-request review (`gh pr edit <N> --repo Foundation-0/math0 --add-reviewer <reviewer> || true`).
   - If a PR has a genuine unfixable local environment blocker, document it clearly and move immediately to the next PR!

After all 3 PRs, delete `$HOME/Projects/expedition/scratch/pr_stage/math0_cr_active6` cleanly and write a `<=25`-line receipt to `$HOME/Projects/expedition/scratch/math0_cr_ci3_receipt.md`.
