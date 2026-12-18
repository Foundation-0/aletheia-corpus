# Task: Finish `facebookresearch/atlas-lean` Bulk Chores & Write `FINDINGS.md` (`vibe/mistral-5-0-nano`)

A prior `mistral-5-0-flash` worker already downloaded the full paginated PR/branch/author-graph dataset and wrote `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/CATALOGUE.md` (13.6 KB), `catalogue.json`, `merged_prs.json`, `branches.json`, `author_graph.json`, and `deep_dive/`.

## Fast Chores (Do All 4, Write Deliverables Cleanly!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/` (including `CATALOGUE.md`, `catalogue.json`, `open_prs.json` or `merged_prs.json`, and all files in `deep_dive/`).
2. **Anti-Duplicate & Overlap Sweep (Python script `check_overlaps.py`):** Scan EVERY open PR, merged PR, and branch in `portal_atlas_lean/` for:
   - Any Erdős problem numbers (`erdos`/`erdős` + `#\d+` or `\d+`), explicitly flagging any match against `{1082, 628, 151, 243, 273, 361, 686, 1056, 311, 642}` and listing ALL Erdős numbers found!
   - Any Bell numbers / OEIS 54767 / Hankel / Stirling / p-adic supercongruence / Bernoulli / Faulhaber / Fuss-Catalan / lattice Gaussian / 600-cell / H4 / 4-design / Jacobson / gauge / Lie / Weierstrass / ECDLP / Kerr / Cerny / trifference / ISP / Fejer-Riesz hits!
   Save the exact structured results to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/overlaps_and_alerts.json`.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`):** Run:
   `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "facebookresearch/atlas-lean" --text "<domain-stripped summary of top theorem clusters & deep_dive operators>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/sop19_interpose.json`
   (pass a rich 150-300 word domain-stripped operator description from `CATALOGUE.md` + `deep_dive/`).
4. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/FINDINGS.md` (STRICTLY `<=35` lines!):**
   - Exact totals: open PRs, merged PRs, closed PRs, branches, top contributors, Lean version/structure, PR velocity.
   - Domain breakdown & top 10–15 highest-signal theorem deep dives (citing exact PR numbers & files from `deep_dive/`).
   - Exact Anti-Duplicate Erdős & Bell/Lattice overlap findings from `overlaps_and_alerts.json`.
   - Top 3–5 `SOP-19` interposition hits across our 7 pillars (`Foundation-0`, `Moissanite-Labs`, `Bayt al-Hikma`, etc.) with bare-operator notes.
   - Staged contribution / cross-pollination opportunities (DO NOT open any PRs or push anything).
   - SHA-256 of `CATALOGUE.md` and `overlaps_and_alerts.json`.
