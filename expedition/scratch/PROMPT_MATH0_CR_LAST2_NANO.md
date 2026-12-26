Finish the LAST TWO remaining open `Foundation-0/math0` PRs with unaddressed `CHANGES_REQUESTED` reviews (30/32 are already fixed, green, and re-requested!):
- **`#117`** (`feat/second-wall-artin-hasse-kummer`, reviewer `orda-aska`)
- **`#97`** (`levent-alpoge-dec7`, reviewer `abu-aska`)

Work inside the ALREADY-CLONED staging directory:
`$HOME/Projects/expedition/scratch/pr_stage/math0_cr_unaddr3/repo`
(run `git checkout -- . && git clean -fd` first!).

For EACH of `#117` and `#97`:
1. Read the FULL latest `CHANGES_REQUESTED` review + inline comments + issue comments:
   - `gh api repos/Foundation-0/math0/pulls/<N>/reviews --paginate`
   - `gh api repos/Foundation-0/math0/pulls/<N>/comments --paginate`
   - `gh api repos/Foundation-0/math0/issues/<N>/comments --paginate`
2. Check out the branch cleanly (`git fetch origin <branch> && git checkout -B <branch> origin/<branch>`).
3. Implement EVERY single requested change cleanly and honestly (zero `sorry`/axioms/`native_decide`/bare `assert`s/internal IDs/`[REDACTED_SECRET:unix_home_path]`; regenerate `SHA256SUMS` cleanly if present and verify `sha256sum -c`).
4. Verify locally (`lake build` if Pure-`Init` Lean touched; 3× R4 Python if `.py` touched).
5. Commit with BOTH `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`. Push cleanly (`git push origin <branch>`, NO force-push).
6. Post a concise PR comment summarizing every review item fixed + verification + new commit SHA, and re-request review (`gh pr edit <N> --repo Foundation-0/math0 --add-reviewer <reviewer> || true`).

After finishing BOTH `#117` and `#97`, delete `$HOME/Projects/expedition/scratch/pr_stage/math0_cr_unaddr3` cleanly and write a `<=20`-line receipt to `$HOME/Projects/expedition/scratch/math0_cr_last2_receipt.md`.
