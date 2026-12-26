Fix the 3 open `Foundation-0/math0` PRs that have UNADDRESSED `CHANGES_REQUESTED` reviews (zero commits since the latest `CHANGES_REQUESTED`, CI currently green):
- **#230** (`feat/towell-fourth-conjecture-even-k-complete`, reviewer `orda-aska`)
- **#117** (`feat/second-wall-artin-hasse-kummer`, reviewer `orda-aska`)
- **#97** (`levent-alpoge-dec7`, reviewer `abu-aska`)

Clone once into `$HOME/Projects/expedition/scratch/pr_stage/math0_cr_unaddr3/repo` from `https://github.com/Foundation-0/math0.git`.

For EACH PR (`#230`, `#117`, `#97`):
1. Read the FULL latest `CHANGES_REQUESTED` review + inline review comments + issue comments:
   - `gh api repos/Foundation-0/math0/pulls/<N>/reviews --paginate`
   - `gh api repos/Foundation-0/math0/pulls/<N>/comments --paginate`
   - `gh api repos/Foundation-0/math0/issues/<N>/comments --paginate`
2. Check out the PR branch cleanly (`git fetch origin <branch> && git checkout -B <branch> origin/<branch>`).
3. Fix EVERY single requested change honestly and completely (README/wording/workflow/SHA256SUMS/Python/Lean — zero `sorry`/axioms/bare `assert`s/internal IDs/`[REDACTED_SECRET:unix_home_path]`; regenerate `SHA256SUMS` cleanly if present and verify `sha256sum -c`).
4. Run the PR's local verification (Pure-`Init` `lake build` + `lake env leanchecker` if Lean files changed; 3× R4 Python if `.py` files changed).
5. Commit with BOTH `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`. Push cleanly (`git push origin <branch>`, NO force-push).
6. Post a concise PR comment listing every review item fixed + verification + new commit SHA, and re-request review (`gh pr edit <N> --repo Foundation-0/math0 --add-reviewer <reviewer> || true`).

After all 3 PRs, delete `$HOME/Projects/expedition/scratch/pr_stage/math0_cr_unaddr3` cleanly and write a `<=25`-line receipt to `$HOME/Projects/expedition/scratch/math0_cr_unaddr3_receipt.md`.
