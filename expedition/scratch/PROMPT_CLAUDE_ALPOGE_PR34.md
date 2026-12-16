You are contributing a high-signal mathematical exposition/deobfuscation PR (our 34th contribution; 32/32 prior PRs merged, PR #549 currently open covering `Guides/MordellPlaneCurves.md`) to our collaborator's public Lean 4 repo `1337isnot1337/alpoge-lean-deobfuscated`.

STRICT RULES:
1. Work inside CWD `$HOME/.cache/aletheia-work/alpoge_pr34` (already cloned fresh from `https://github.com/1337isnot1337/alpoge-lean-deobfuscated.git` at latest `main`, with `fork` remote set to `https://github.com/ahrazzle/alpoge-lean-deobfuscated.git`).
2. DO NOT run `lake build` locally (this repo uses Lean v4.34.1 + full Mathlib; GitHub Actions CI verifies Lean builds).
3. DO NOT touch `Guides/MordellPlaneCurves.md` (already in open PR #549) or duplicate any Guide already present on `main` or in open PRs! First check `ls Guides/` and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30` so your chosen target has ZERO overlap with existing Guides or open PRs.
4. Pick ONE high-value, currently un-guided core mathematical Lean module/cluster in `Alpoge/` (check `git log -n 20 --oneline` and `Guides/` and `README.md` / `CONTRIBUTING.md` / `Guides/README.md` to match the repo's exact Guide format, cross-link style, and maintainer preferences!).
5. Write an accurate, theorem-by-theorem mathematical Guide (`Guides/<Topic>.md`) that:
   - Cites ONLY exact, verbatim declaration names, file paths, and line numbers verified directly from the Lean source files on `main` (ZERO hallucinated theorem names or unverified claims!).
   - Explains the mathematical architecture cleanly: definitions, main lemmas, proof strategy, dependency flow, and how the module plugs into Alpoge's overall proof of average rank / Selmer / Chabauty / height / geometry-of-numbers machinery.
   - Updates `Guides/README.md` (or index table) ONLY if the repo's convention links new guides there without causing merge conflicts — check recent merged Guide PRs via `git log -n 15 --stat` first!
6. Writing voice & hygiene:
   - Direct, crisp, technically dense prose (author **Ahraz Arifuddin** — run `git config user.name "Ahraz Arifuddin"` before committing).
   - ZERO internal tracking IDs, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor mentions, ZERO `Co-Authored-By` trailers.
7. Ship cleanly:
   - Create branch `docs/guide-<short-topic>`, commit your changes, run `git push -q -u fork docs/guide-<short-topic>` (NEVER `--force-with-lease`), and open a PR against `1337isnot1337/alpoge-lean-deobfuscated` `main` using `gh pr create --repo 1337isnot1337/alpoge-lean-deobfuscated --head ahrazzle:docs/guide-<short-topic> --base main --title "..." --body-file - <<'EOF'`.
   - Wait 10s or check `gh pr view` once to verify the PR URL and clean diff (`git diff --stat main`).
8. Write a compact receipt (`<= 12` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/alpoge_pr34_receipt.txt`:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `TARGET_GUIDE=...`
   - `SOURCE_MODULES=...`
   - `THEOREMS_CITED=...`
   - `OVERLAP_CHECK=NONE`
   - `VERDICT=PASS`
