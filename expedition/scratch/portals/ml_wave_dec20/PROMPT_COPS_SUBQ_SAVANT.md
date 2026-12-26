You are executing a targeted recovery + portal excavation strike on `1337isnot1337/cops` (`LPI-205`, `SOP-9`, `SOP-18`, `SOP-19`, ZERO Claude / ML-safe).

### Mission 1 — Forensic Hunt for Any Unposted `1337isnot1337/cops` PR / Draft / Analysis
The PI remembers drafting or preparing a PR for `1337isnot1337/cops` earlier that was never posted. Search THOROUGHLY (do NOT guess or skim!):
1. Local filesystem search across `$HOME/Projects/expedition`:
   - `find "$HOME/Projects/expedition/scratch" -iname '*cops*' 2>/dev/null`
   - `rg -in '1337isnot1337/cops|\bcops\b' "$HOME/Projects/expedition/cartography/" "$HOME/Projects/expedition/verification/AUDIT_LOG.md" | head -n 60`
   - Search `$HOME/Projects/expedition/scratch/` for any markdown receipts, prompts, diffs, patches, `.lean` or `.py` files mentioning `cops`!
   - Check `$HOME/Projects/` (top 2 levels) for any cloned `cops` repo or staging directory!
2. GitHub state check via `gh`:
   - Check `gh api repos/1337isnot1337/cops` (default branch, description, languages, license, `CONTRIBUTING.md`).
   - Check `gh pr list --repo 1337isnot1337/cops --state all --limit 50` (did `ahrazzle` ever open a PR, or are there open/merged PRs?).
   - Check `gh issue list --repo 1337isnot1337/cops --state all --limit 30`.
   - Check if `ahrazzle/cops` fork exists (`gh api repos/ahrazzle/cops` and its branches via `gh api repos/ahrazzle/cops/branches` + compare against upstream!).
   - Check `gh api repos/1337isnot1337/cops/branches` (`SOP-9`: non-main branches!).

### Mission 2 — Deep Portal Excavation of `1337isnot1337/cops` & PR-Ready Opportunities
1. Clone `https://github.com/1337isnot1337/cops` into `$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/cops_repo` (read-only inspection).
2. Read its README, directory structure, core source files, tests, open issues, and open PRs in FULL (no skimming!).
3. Run `SOP-19` Turn-0 Domain-Stripped Interposition:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "1337isnot1337/cops" --text "<domain-stripped primitives>" --json`
4. Determine:
   - **If an unposted PR/draft WAS found:** exact file paths / branch / commit SHA / diff summary, whether it still applies cleanly to current `1337isnot1337/cops` `main`, and whether any gaps need fixing before posting!
   - **If NO unposted PR/draft exists (only earlier portal notes/todos):** exact evidence proving why (exact search results) + **Top 2–3 concrete, high-value, non-colliding PR opportunities** for `1337isnot1337/cops` (bugs, verification gaps, mathematical/formal upgrades, or direct transfers from our verified Aletheia/Verge/Math0 work!).

Write your complete structured report to:
`$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/REPORT_COPS_RECOVERY.md`
AND write a tight executive summary (`<=30` lines) to:
`$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_COPS_RECOVERY.md`.
