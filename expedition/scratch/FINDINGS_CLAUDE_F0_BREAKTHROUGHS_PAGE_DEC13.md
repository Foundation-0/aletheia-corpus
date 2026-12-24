# Receipt: fdn0.org/breakthroughs/ subpage (Foundation-0/f0)

- PR: https://github.com/Foundation-0/f0/pull/83 (OPEN, not merged), branch `feat/breakthroughs-subpage`
- HEAD SHA: 9b78720d5e925ff413bd8f46d57ed935612827c8 (3 unsquashed commits: d027e38 data, 5e56045 page, 9b78720 nav); `git status` clean
- Added (7): docs/breakthroughs/{index.html,page.css,page.js}, docs/data/breakthroughs.json (byte-identical to the catalog), docs/data/breakthroughs.schema.json, scripts/validate_breakthroughs.py, docs/assets/og-breakthroughs.png (+ scripts/og/cards/breakthroughs.html)
- Modified (24): scripts/check_site.py (check 7 runs the validator), tests/run_site_corruptions.py (+4 cases), scripts/og/shoot-page.mjs, 20 nav pages + home callout (docs/index.html) + Research jump link
- docs/assets/f0.css and f0.js are untouched
- Nav: Breakthroughs (02) between Ledger (01) and Research (03) in `.nav` and `.menu-panel` on all 20 pages that carry them; aria-current on the new page; home `.bench` band "Explore 45 verified breakthroughs" (counts are gated against the data)
- `python3 -I -B scripts/check_site.py`: "site gate: all checks pass" (exit 0; also under -O)
- `scripts/gate.py`: exit 0. tests/run_{discussions,gate_corruptions,golden,org,regressions,site_corruptions}.py: all exit 0
- run_site_corruptions: 9/9 PASS (good data accepted; 8 corruptions blocked, including the 4 new breakthrough cases)
- `validate_breakthroughs.py --markdown`: matches the 6 domain tables of f0#82 line for line
- `node scripts/prerender.mjs`: breakthroughs page baked (14 parts); `--check` 0 out of date for breakthroughs/home/research. writing/index.html is out of date on main too (pre-existing)
- `gh pr checks 83`: check (site.yml) pass 16s; prerender pass 1m5s
- `aletheia audit-check` on the 31 changed files: status=PASS, leak_count 0, path_findings 0, safety_findings 0
- Visual: light/dark at 1440px, 375px and 320px (no horizontal scroll), no-JS (45 cards readable), dialog, table, keyboard, ?q= XSS probe (rendered as text)
- Known: at 1141-1150px viewports the 8-link header overflows by up to 10px, and it uses the right gutter up to ~1215px; the fix needs f0.css (raise the .nav breakpoint to ~1220px), which was left untouched; flagged in the PR
- Issue #82: still OPEN; the PR body uses `Refs #82` (no closing keyword)
