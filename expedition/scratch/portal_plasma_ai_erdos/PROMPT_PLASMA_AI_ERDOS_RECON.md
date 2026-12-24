# Task: Reconnaissance of `plasma-ai/erdos` + Inventory of Our Verified Erdős Solves

Run read-only GitHub + local repository checks and write a dense, structured report (`<=45 lines` summary in `SUMMARY_PLASMA_RECON.md` + full details in `PLASMA_AI_ERDOS_RECON.md`) under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/`

## Part 1 — Inspect `plasma-ai/erdos` (and `plasma-ai` Public Repos)
1. Metadata & README & Contributing rules:
   - `gh repo view plasma-ai/erdos --json name,description,defaultBranchRef,licenseInfo,url,isFork,parent,stargazerCount`
   - Fetch root file tree (`gh api repos/plasma-ai/erdos/contents --jq '.[].name'`), `README.md`, `CONTRIBUTING.md` (if present), `lean-toolchain` (if present), `lakefile.lean` / `lakefile.toml` (if present), and any `erdos` directory layout.
2. Open & recently merged PRs + non-main branches (`SOP-9`):
   - `gh api repos/plasma-ai/erdos/branches --jq '.[].name'`
   - `gh pr list -R plasma-ai/erdos --state all --limit 25 --json number,title,state,author,headRefName,mergedAt`
   - `gh issue list -R plasma-ai/erdos --state open --limit 15 --json number,title,author`
   - Inspect 1–2 recently merged PRs (`gh pr view <N> -R plasma-ai/erdos --json title,body,files`) so we match their EXACT file naming, Lean/LaTeX/Markdown format, axiom checks, and PR template!
3. Author-Graph Quick Scan (`SOP-10`):
   - `gh repo list plasma-ai --limit 20 --json name,description,updatedAt,isPrivate,stargazerCount` (strictly public repos).

## Part 2 — Inventory ALL Our Verified Erdős Solves Ready for `plasma-ai/erdos`
Check EVERY verified Erdős solve we already have in:
1. `Foundation-0/math0` open/merged PRs & branches (`gh pr list -R Foundation-0/math0 --state all --search "erdos OR Erdos OR Erdős" --limit 30 --json number,title,state,headRefName,url` and check our Erdős tracking issue `gh issue view 173 -R Foundation-0/math0 --json body`).
2. Local compiled Lean files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/` (including `Erdos977OrderClass.lean`, `ManyTermsUnlocks.lean`, plus any `#367/#935/#393/#936/#364/#977` closures from `math0#190` and `atlas-lean#59229/#59231/#59233`) and `[REDACTED_SECRET:unix_home_path]/Projects/math0` (check remote branches `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 branch -r | grep -iE 'erdos|abc'`).
3. Classify EVERY solve cleanly into:
   - **Standalone Mathlib / Lean 4 (no `abc-lean` dependency)** vs
   - **Depends on `lsernau/abc-lean` (`Theorems.abc`)** vs
   - **Natural-language / LaTeX / exact-computation proof (or Python-verified)**.
   - Check which problem numbers are ALREADY solved in `plasma-ai/erdos` so we have ZERO duplicate collisions!

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/PLASMA_AI_ERDOS_RECON.md` (full inventory, exact PR format, collision table, and recommended submission batch).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/SUMMARY_PLASMA_RECON.md` (**strictly `<=35 lines`** for fast coordinator ingestion: repo format/toolchain, exact conventions, collision check, and crisp list of our ready-to-submit Erdős solves!).
