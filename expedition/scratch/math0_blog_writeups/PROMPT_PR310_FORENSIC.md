Quick forensic check (finish within 45s):
1. Search `$HOME/Projects/expedition/scratch/` AND `$HOME/Projects/math0` (and git branches/worktrees of `math0`, specifically PR #309, #310, #311, #312, plus `content/blog/01-*`) for `1/3`, `edit distance`, `balanced blow-up`, `650`, `2942`, and `REPORT_GIRTH9_AND_STABILITY.md`.
2. Read lines 190-300 of `REPORT_GIRTH9_AND_STABILITY.md` (either locally in `$HOME/Projects/math0` or from `gh api` on commit `92341fd1e8456abdf56422e90db7d8ccd876ad71`) and lines 1-140 of `content/blog/01-odd-girth-bipartization-and-blow-up-stability.md` (in `$HOME/Projects/expedition/scratch/math0_blog_writeups/`).
3. Determine with 100% precision:
   - Where did the `O(ε^{1/3} N^2)` edit-distance claim in Post 1 originate? Cite exact file + line!
   - Does ANY complete proof of `O(ε^{1/3} N^2)` edit distance to a balanced blow-up exist anywhere in our repo or scratch for `n=7` and `n=9`? Or did `REPORT_GIRTH9_AND_STABILITY.md` explicitly prove ONLY the degree-deviation + layer-mean-square stability (`650` and `2942`) and leave edit-distance stability `[OPEN]`?
   - Also quote the EXACT proved theorem statements in `REPORT_GIRTH9_AND_STABILITY.md` (specifically the constants `650` and `2942` and what quantities they bound).
Write a crisp `<=35` line report to `PR310_FORENSIC_FINDING.md`. Do NOT edit any repo or post to GitHub.
