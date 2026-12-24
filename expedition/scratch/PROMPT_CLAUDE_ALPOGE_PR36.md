You are contributing a high-signal mathematical exposition PR (our 36th contribution; 34/34 prior PRs merged, PR #594 currently open covering `Guides/ErdosSzemeredi.md`) to our collaborator's public Lean 4 repo `1337isnot1337/alpoge-lean-deobfuscated`.

STRICT RULES:
1. Clone `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` fresh into `$HOME/.cache/aletheia-work/alpoge_pr36` (NEVER `/tmp` tmpfs, NEVER SSH), add remote `fork` pointing to `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`, and configure `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
2. Read `$HOME/.agents/skills/apros/SKILL.md` for crisp, direct mathematical prose style.
3. DO NOT run `lake build` locally (this repo uses Lean v4.34.1 + full Mathlib; GitHub Actions CI verifies builds).
4. DO NOT touch `Guides/ErdosSzemeredi.md` (already in open PR #594)! First inspect `ls -la Guides/`, `git log -n 20 --stat`, and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30` so your chosen target has ZERO overlap with any open PR or recently merged guide.
5. Pick ONE focused, high-value target in `Guides/` (either a missing Guide for a core un-guided cluster in `P/`/`Alpoge/`, OR a crisp, theorem-by-theorem completion of a missing section / thin section in an existing Guide — similar in scope to #574 and #594 so you finish well inside 360 seconds!):
   - Cite ONLY exact, verbatim declaration names, file paths, and line numbers verified directly from the Lean source files on `main` (ZERO hallucinated theorem names or unverified claims!).
   - Explain the mathematical architecture cleanly: definitions, main lemmas, proof strategy, and dependency flow.
6. Hygiene (ZERO leaks):
   - ZERO internal tracking IDs, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor mentions, ZERO `Co-Authored-By` trailers.
7. Ship cleanly:
   - Create branch `docs/guide-<short-topic>`, commit your changes cleanly, push with `git push -q -u fork docs/guide-<short-topic>` (NEVER `--force-with-lease`), and open a PR against `1337isnot1337/alpoge-lean-deobfuscated` `main` using `gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:docs/guide-<short-topic> --base main --title "..." --body-file - <<'EOF'`.
   - Confirm `PR_URL`, `COMMIT_SHA`, and `git diff --stat main`, then IMMEDIATELY remove `$HOME/.cache/aletheia-work/alpoge_pr36` (`rm -rf`).
8. Write a compact receipt (`<= 12` lines, ZERO host paths) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_pr36_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `TARGET_GUIDE=...`, `SOURCE_MODULES=...`, `THEOREMS_CITED=...`, `DIFF_STAT=...`, `OVERLAP_CHECK=NONE`, `WORKTREE_CLEANED=YES`, `VERDICT=PASS`.
