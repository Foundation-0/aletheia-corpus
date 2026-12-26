# W18-AP1 — Low-Overhead Portal Excavation & Convergence Match for `autoprize.org/docs` (`LPI-221`)

## Objective
The PI wants to participate opportunistically in a peer's initiative at **`https://autoprize.org/docs`** — **NOT** as a main focus, strictly checking whether any of our existing verified math or ML breakthroughs/convergences already solve or give us a decisive advantage on open problems listed there.

## Strict Constraints
- Public-only web fetch (NEVER bypass CAPTCHAs, auth walls, or anti-bot gates — if gated, log cleanly and stop).
- NEVER write to `/tmp`; write all snapshots & reports under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/`.
- ZERO bare `assert`s; ZERO fabricated problem statements or claims (`Law 4`).
- DO NOT submit anything externally yet (`SOP-23` third-party gate — scout, map, and rank first!).

## Steps
1. **Excavate `https://autoprize.org/docs` (and linked open problem pages/APIs/repos, depth 1→2, cycle-safe, `SOP-18`):**
   - Fetch `https://autoprize.org/docs` (and `https://autoprize.org/` plus any linked `/problems`, `/bounties`, `/api`, or GitHub links discovered on the docs page).
   - Save raw HTML/JSON/text snapshots into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/raw/`.
   - Extract:
     - Exact rules, submission mechanics, verification format (e.g., Lean 4 / Python / PR / API / prize structure / deadlines / AI disclosure rules).
     - Complete inventory of currently open problems (IDs, titles, exact formal statements/targets, bounties/status, any existing submissions/attempts).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19`) Against Our Existing Verified Corpus:**
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "AutoPrize Open Problems (autoprize.org/docs)" --text "<concise domain-stripped problem primitives>" --json` (save output to `interpose_hits.json`).
   - Also cross-check the open problems directly against our recent verified holdings in `cartography/PI_IDEAS_LEDGER.md`, `Foundation-0/math0` (recent PRs / Erdős / BSD / Collatz / Goldbach / Schur-complement / matmul / Strassen / Catalan / ABC / Holospheric theorems), `Foundation-0/continuum`, and `Moissanite-Labs/{interp,quant,train,kernels}`.
   - Apply **Law 5 (`Stage A → Stage B` bare-operator match, ZERO vocabulary smuggling)**: only flag problems where we have a **genuinely verified theorem, Lean proof, exact algorithm, or decisive structural shortcut**!
   - Rank top 0–5 highest-leverage opportunistic targets (`IMMEDIATE_SOLVE`, `STRONG_ADVANTAGE`, `WATCH_ONLY`, `SKIP`).
3. **Log `LPI-221` (`SOP-12` & `SOP-7`):**
   - Append `LPI-221` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (single valid JSON line) and add a concise entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/REPORT_W18_AUTOPRIZE_EXCAVATION.md` — full rules, submission spec, complete open-problem inventory, and Law-5 ranked convergence table.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/RECEIPT_W18_AUTOPRIZE.md` — strictly **`<= 18 lines`**: site status, submission format, # open problems found, top 1–5 direct convergence matches (if any) with honest verdict, and recommended opportunistic strike(s) or `NO_HIGH_LEVERAGE_MATCH`.
