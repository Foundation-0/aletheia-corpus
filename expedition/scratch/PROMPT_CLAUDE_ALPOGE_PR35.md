You are contributing a high-signal mathematical exposition/deobfuscation PR (our 35th contribution; 34/34 prior PRs merged, including #549 and #574!) to our collaborator's public Lean 4 repo `1337isnot1337/alpoge-lean-deobfuscated`.

STRICT RULES:
1. Clone `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` fresh into `$HOME/.cache/aletheia-work/alpoge_pr35` (NEVER `/tmp` tmpfs, NEVER SSH), add remote `fork` pointing to `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`, and configure `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
2. Read `$HOME/.agents/skills/apros/SKILL.md` for crisp, direct mathematical prose style.
3. DO NOT run `lake build` locally (this repo uses Lean v4.34.1 + full Mathlib; GitHub Actions CI verifies builds).
4. Inspect `ls -la Guides/`, `git log -n 25 --stat`, `README.md` / `CONTRIBUTING.md` / `Guides/README.md`, and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30` so your chosen target has ZERO overlap with any open PR or recently completed work.
5. Pick ONE high-value mathematical exposition target in `Guides/` (preferring either a currently un-guided core module/cluster in `Alpoge/`, OR a substantive theorem-by-theorem completion/deepening of a thin or partial Guide, matching recent merged PRs like #549 and #574):
   - Cite ONLY exact, verbatim declaration names, file paths, and line numbers verified directly from the Lean source files on `main` (ZERO hallucinated theorem names or unverified claims!).
   - Explain the mathematical architecture cleanly: definitions, main lemmas, proof strategy, dependency flow, and how the module plugs into Alpoge's overall proof machinery.
   - Update `Guides/README.md` ONLY if adding a brand-new Guide and only in the exact format used by recent merged PRs.
6. Hygiene (ZERO leaks):
   - ZERO internal tracking IDs, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor mentions, ZERO `Co-Authored-By` trailers.
7. Ship cleanly:
   - Create branch `docs/guide-<short-topic>`, commit your changes cleanly, push with `git push -q -u fork docs/guide-<short-topic>` (NEVER `--force-with-lease`), and open a PR against `1337isnot1337/alpoge-lean-deobfuscated` `main` using `gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:docs/guide-<short-topic> --base main --title "..." --body-file - <<'EOF'`.
   - Confirm the PR URL and clean `git diff --stat main`, then IMMEDIATELY remove `$HOME/.cache/aletheia-work/alpoge_pr35` (`rm -rf`).
8. Write a compact receipt (`<= 12` lines, ZERO host paths) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_pr35_receipt.txt`:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `TARGET_GUIDE=...`
   - `SOURCE_MODULES=...`
   - `THEOREMS_CITED=...`
   - `DIFF_STAT=...`
   - `OVERLAP_CHECK=NONE`
   - `WORKTREE_CLEANED=YES`
   - `VERDICT=PASS`
