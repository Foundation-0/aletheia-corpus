# Task: Lossless Excavation & Turn-0 Interposition of `Moissanite-Labs/weft-loom#61`

Excavate ALL peer input on `https://github.com/Moissanite-Labs/weft-loom/pull/61` (PR body, commits, files changed, full diff or key code/equations, issue comments, review comments, and author public repos/branches if any new peer author) and run Turn-0 domain-stripped interposition (`SOP-19`).

## Hard Safety Rules
- **NEVER** run `pkill` or `killall`.
- Cap every shell command with `timeout 45`.
- Write outputs inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/`.

## Exact Steps
1. Fetch complete PR #61 metadata, comments, reviews, commits, and file list via `gh`:
   - `timeout 45 gh pr view 61 --repo Moissanite-Labs/weft-loom --json number,title,author,state,url,headRefName,baseRefName,createdAt,updatedAt,body,commits,files,comments,reviews > pr61_meta.json`
   - `timeout 45 gh api repos/Moissanite-Labs/weft-loom/pulls/61/comments > pr61_review_comments.json`
   - `timeout 45 gh pr diff 61 --repo Moissanite-Labs/weft-loom > pr61.diff`
   - Also check `gh pr list --repo Moissanite-Labs/weft-loom --state all --limit 10` briefly to note context relative to adjacent PRs (#60, #62, etc.).
2. Read the PR body, all comments, all review comments, and all substantive files/equations/claims/benchmarks/code in `pr61.diff` (read every single line of comments/body/code so NOTHING is skimmed or dropped!).
3. Run Turn-0 Domain-Stripped Interposition (`SOP-19`) on the stripped bare mathematical/algorithmic operators from PR #61:
   `timeout 45 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "weft-loom PR #61 peer input" --text "<domain-stripped primitives and equations>" --json > interpose_pr61.json`
4. Write TWO files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/weft_loom_pr61/`:
   - `PR61_EXCAVATION.md`: Complete lossless extraction (PR metadata, author, exact peer claims, verbatim equations/numbers/code snippets, open questions/critiques/suggestions raised by the peer, concrete testable hypotheses & kill gates, and top `portal_ingest_interpose.py` hits across our 7 pillars).
   - `SUMMARY.md`: Ultra-compact coordinator briefing (**strictly <= 35 lines**, `<= 2500 B`): author, title, core peer insight/finding, exact numbers/equations, whether it touches ML/RL (for H4 routing vs Opus 5.6 pure math Stage 1 -> Astra Stage 2!), top convergence hits, and recommended next strike.
