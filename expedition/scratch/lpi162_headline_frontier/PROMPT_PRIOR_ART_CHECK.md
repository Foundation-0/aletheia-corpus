# Fast Prior-Art Check: Foundation-0/math0 recent PRs + openai/math (Beal / Fermat-Catalan)

Run these quick read-only GitHub API / `gh` checks and write a `<=25`-line summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/PRIOR_ART_CHECK_BEAL_FC.md`:

1. List the last 30 PRs (open + merged) on `Foundation-0/math0`:
   `gh pr list -R Foundation-0/math0 --state all --limit 30 --json number,title,state,headRefName,createdAt`
   Check specifically if ANY PR in `Foundation-0/math0` already covers Fermat–Catalan, Beal, Brocard, Hall, Pillai, or Silverman/Wieferich! If any PR looks related (e.g. `abc`, `fermat`, `catalan`, `beal`, `diophantine`, `erdos`), inspect its changed files via `gh pr view <N> -R Foundation-0/math0 --json files`.
2. Inspect `openai/math` on GitHub (`gh api repos/openai/math/git/trees/main?recursive=1` or `gh api repos/openai/math/contents` + recent commits + `README.md` + open PRs):
   Specifically check EVERYTHING related to **Beal's conjecture**, **Fermat–Catalan**, **Brocard**, **Hall**, **Pillai**, **Silverman/Wieferich**, or **abc**! Report exact file paths, theorem statements, whether unconditional or conditional on `abc`, and commit dates.
3. Write a concise `<=25`-line report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/PRIOR_ART_CHECK_BEAL_FC.md` with exact facts (zero speculation).
