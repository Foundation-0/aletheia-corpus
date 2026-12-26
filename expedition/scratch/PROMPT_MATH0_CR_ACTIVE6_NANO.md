Fix ALL 6 open `Foundation-0/math0` PRs that have either unaddressed `CHANGES_REQUESTED` reviews or failing CI:
- **#277** (`feat/erdos-811-rainbow-cliques-conjecture`) — failing CI (`Lean build, axiom audit...`) + `orda-aska` review
- **#271** (`feat/erdos-635-window-exact-max-card`) — failing CI (`Lean 4.36.0 build, axiom...`) + `orda-aska` review
- **#230** (`feat/towell-fourth-conjecture-even-k-complete`) — unaddressed `orda-aska` `CHANGES_REQUESTED`
- **#197** (`feat/daze-conserved-current-obstruction`) — failing CI (`Lean build, axiom audit...`) + `abu-aska` review
- **#117** (`feat/second-wall-artin-hasse-kummer`) — unaddressed `orda-aska` `CHANGES_REQUESTED`
- **#97** (`levent-alpoge-dec7`) — unaddressed `abu-aska` `CHANGES_REQUESTED`

Work inside a single clean staging clone at:
`$HOME/Projects/expedition/scratch/pr_stage/math0_cr_active6/repo`
(clone once from `https://github.com/Foundation-0/math0.git`, then `git fetch origin <branch> && git checkout -B <branch> origin/<branch>` for each PR).

For EACH of the 6 PRs (in order: `#277`, `#271`, `#197`, `#230`, `#117`, `#97`):
1. Read the FULL latest `CHANGES_REQUESTED` review(s), inline review comments, and PR comments via `gh api`:
   - `gh api repos/Foundation-0/math0/pulls/<N>/reviews --paginate`
   - `gh api repos/Foundation-0/math0/pulls/<N>/comments --paginate`
   - `gh api repos/Foundation-0/math0/issues/<N>/comments --paginate`
   - For `#277`, `#271`, `#197`: also fetch the failed CI job log via `gh pr checks <N> --repo Foundation-0/math0` and `gh run view <run_id> --repo Foundation-0/math0 --log-failed | tail -n 80`.
2. Fix EVERY single requested change and CI failure honestly and completely:
   - Never weaken theorems, add `sorry`/`axiom`/`native_decide`, disable CI checks, or fake results.
   - For Lean studies: run `lake build` (with `--wfail` if Lean 4.36.0) and `lake env leanchecker` on modified modules; confirm zero warnings and standard axioms only.
   - For Python verifiers: run all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), 0 bare `assert`s.
   - If `SHA256SUMS` or checksum manifests exist in the study directory, regenerate them cleanly AFTER edits and verify `sha256sum -c`.
   - Zero internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `Track S`) and zero `[REDACTED_SECRET:unix_home_path]` paths in any committed file.
3. Commit with BOTH:
   - `GIT_AUTHOR_NAME="Ahraz Arifuddin"` `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`
   - `GIT_COMMITTER_NAME="Ahraz Arifuddin"` `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Never force-push (`git push origin <branch>` only).
4. Post a concise PR comment (`gh pr comment <N> --repo Foundation-0/math0 --body ...`) summarizing each review/CI blocker fixed, local verification run, and the new commit SHA; also re-request review from the requesting reviewer (`gh pr edit <N> --repo Foundation-0/math0 --add-reviewer <login> || true`).
   - If any PR has a genuine mathematical blocker that cannot be solved cleanly within this run, DO NOT push a broken fix — document the exact blocker honestly in the receipt and move cleanly to the next PR!
5. After finishing all 6 PRs, delete `$HOME/Projects/expedition/scratch/pr_stage/math0_cr_active6` cleanly.
6. Write a concise `<=30`-line receipt to:
   `$HOME/Projects/expedition/scratch/math0_cr_active6_receipt.md`
   listing each PR (`#277, #271, #197, #230, #117, #97`), exact status (`FIXED_PUSHED` / `BLOCKED`), new commit SHA, what was fixed, and verification commands passed.
