# Task: Nested-Link (`math.mit.edu/~drew/alpoge-anon-claude/`) & Sibling-Repo (`lsernau/grh-lean`) Excavation (`SOP-10`, `SOP-18`)

**STRICT `H4` COMPLIANCE:** Zero Claude. Read-only web/API recon (do NOT touch `portal_lsernau_abc_lean/repo/`).

## Steps
1. Fetch `https://math.mit.edu/~drew/alpoge-anon-claude/` (via `curl -sL` or python `urllib`) and list ALL linked files/PDFs/tarballs/notes/timestamps/announcements! Compare with what changed vs Dec 14, 2026 (did Drew Sutherland / Alpöge et al. drop a new ABC / Vojta / Mordell / unified proof release today?). Download any small text/HTML/README/abstracts into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/alpoge_site/`.
2. Inspect sibling repo `lsernau/grh-lean` via `gh api` (README, file tree, latest commits, issues, PRs, Lean toolchain, theorem list, how it relates to `lsernau/abc-lean`!).
3. Check GitHub search (`gh search repos` or `gh api` — NO rate-limit spam, 1-2 queries max) for any sibling repos or forks mentioning `abc-lean` or `alpoge-anon-claude` or `lsernau` today (`2026-12-18`).

## Output Required
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/NESTED_PORTALS_SUMMARY.md` (**STRICTLY `<= 35` lines**, exact URLs, timestamps, proof attribution, exact relationship between `alpoge-anon-claude`, `lsernau/grh-lean`, and `lsernau/abc-lean`, plus any new papers/PDFs/notes found!).
