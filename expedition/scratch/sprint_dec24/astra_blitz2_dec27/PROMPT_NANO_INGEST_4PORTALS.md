# Task: SOP-12/18/19 Portal Ingestion & Author-Graph Scan for 4 New PI Portals

You are a disciplined cartography & portal-ingestion engineer (SOP-9, SOP-10, SOP-12, SOP-18, SOP-19).

## 4 New Portals to Excavate & Record (Zero Drop!)
1. `https://github.com/algorithmicsuperintelligence/openevolve`
2. `https://github.com/heht24-cyber/fmm-oblique-records`
3. `https://github.com/dronperminov/fastmatrixmultiplication`
4. `https://jacobbudnitz.com/mathematics`

## Exact Steps
1. **Enumerate Public Metadata (SOP-9 & SOP-10):**
   - Using `gh api` (public repos only, `isPrivate==false`, zero secrets), enumerate for `algorithmicsuperintelligence/openevolve`, `heht24-cyber/fmm-oblique-records`, and `dronperminov/fastmatrixmultiplication`:
     - repo description, default branch, non-default branches, open PRs, recent commits, and sibling public repos of each owner (`heht24-cyber`, `dronperminov`, `algorithmicsuperintelligence`).
   - Fetch `https://jacobbudnitz.com/mathematics` (via `curl -fsSL` or Python `urllib`, cycle-safe, public-only, zero CAPTCHA bypass) and list all mathematical solves/papers/GitHub links found on that page.
2. **Run SOP-19 Domain-Stripped Interposition (`portal_ingest_interpose.py`):**
   - For each of the 4 portals (stripped to bare primitives — MAP-Elites/cascade verification/counterexample-feedback, oblique/flip-graph bilinear tensor rank & addition chains, and Budnitz's exact mathematical operators), run:
     `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare-operator text>" --json`
   - Capture top cross-pillar hits cleanly.
3. **Update Living Disk-Backed Docs (SOP-7 & SOP-12):**
   - Append concise entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (valid JSONL, 1 line per portal/insight) for these 4 portals + the `OPUS_V22` / `CLOUD37_ULTRA` breakthroughs.
   - Append a crisp portal batch section to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` with repo/branch/PR counts, Budnitz solve catalog, and SOP-19 interposition hits.
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` tail and add the new living PI threads cleanly (`ALIVE`), noting active dispatch to `LOCAL49_FAST_ULTRA`, `LOCAL50_FAST_ULTRA`, and `LOCAL51_FAST_ULTRA`.
4. **Write Compact Receipt (`<= 35 lines`):**
   Write summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/NANO_INGEST_4PORTALS_RECEIPT.md` listing branch/PR counts, sibling public repos discovered, Budnitz solves count, top SOP-19 interposition hits, and updated ledger line/byte counts.
