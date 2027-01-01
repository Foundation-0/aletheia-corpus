# Lossless T0 Excavation + SOP-9/10/18/19 Interposition: `https://www.oddish.app/share/MUpSLbyby5_iZQpmHi8t-qnbZZ6AgdX4KgERqkm5pGE`

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_frontier_rsi_oddish/oddish`.
You have full shell/network access (`curl`, `python3`, `gh`, `git`). Public endpoints ONLY; ZERO CAPTCHA/anti-bot bypass (if the page is CAPTCHA-gated or auth-walled, STOP immediately and report the exact block honestly!).

## Exact Excavation Tasks
1. **Lossless T0 Harvest (`SOP-18`):**
   - Fetch `https://www.oddish.app/share/MUpSLbyby5_iZQpmHi8t-qnbZZ6AgdX4KgERqkm5pGE` (check raw HTML, embedded Next.js/JSON state `__NEXT_DATA__` / Remix / SvelteKit / API metadata if present cleanly via standard HTTP GET; do NOT bypass any challenge!).
   - Extract the COMPLETE shared content (title, author, text, equations, code, links, claims) and save verbatim to `oddish_t0.txt`.
   - Follow ALL public depth 1->2 outbound links (papers, GitHub repos, HF models/datasets, benchmarks). For any linked GitHub repo, run `SOP-9` (non-main branches + open PRs via `gh api`) and `SOP-10` (author public repos `isPrivate==false`). Save full DAG to `LINK_DAG_ODDISH.md`.
2. **Stage A -> Stage B Bare-Operator Extraction (`Law 5`) & 7-Pillar Interposition (`SOP-19`):**
   - Strip vocabulary to exact mathematical/algorithmic/physical operators, invariants, bounds, and failure modes.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-462 Oddish Share" --text "<concise bare-operator summary>" --json` across our 7 pillars.
   - If a crisp finite mathematical/algorithmic claim is testable in exact stdlib `int`/`Fraction` Python in <=60s, write & 3-mode verify `verify_oddish_probe.py` (zero floats, zero bare `assert`s, `PYCACHE=0`).
3. **Deliverables:**
   - Write `ODDISH_T0_REPORT.md` and a <=12-line `ODDISH_RECEIPT.md` (exact status — `HARVESTED` or `BLOCKED_JS_OR_GATE` — title, key operators/claims, linked repos/PRs, 7-pillar hits or honest `NO_FORCED_LINK`, report SHA-256, and concrete ultra-Astra follow-up targets if any).
