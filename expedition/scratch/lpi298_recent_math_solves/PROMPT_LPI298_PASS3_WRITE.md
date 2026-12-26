# LPI-298 Pass 3: Compile Already-Harvested Data into Final Sweep Report (ZERO WEB FETCHES)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/`

All web harvesting is ALREADY DONE and saved locally in:
- `PASS1_HARVEST_SUMMARY.txt` (GitHub/Erdos/blog URLs harvested in Pass 1)
- `sweep2_out.txt` (GitHub recent solves + erdosproblems.ai + erdosproblems.com + Tao/formal-conjectures/atlas-lean/etc.)
- `synth_out.txt` (48 strong-match unportalled Dec 2026 arXiv math solves parsed from 994 unique recent papers)
- `raw2/` (raw local files from Pass 2)

DO NOT make ANY network / curl / web requests. Work strictly from these local files plus `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`!

## Tasks (complete in <= 150 seconds, 1-2 python scripts):
1. Deduplicate all candidate solves from `synth_out.txt`, `sweep2_out.txt`, and `PASS1_HARVEST_SUMMARY.txt` against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (case-insensitive arXiv ID, GitHub `owner/repo`, and Erdos problem number). Exclude anything already portalled (e.g., `1337isnot1337/solved-conjectures` is already `LPI-297`; note it as cross-checked).
2. Check collision against our 14 active Erdos targets (`#49, #147, #223, #308, #361, #465, #478, #579, #616, #642, #724, #908, #1060, #1094`) and rank ALL genuinely NEW unportalled solves into tiers:
   - **P0 (Immediate frontier math / direct pillar convergence):** Vojta height/GCD proofs (`2612.33126`, `2612.27652`), Kalai $3^d$ certified proof (`2612.32282`), Borodin-Kostochka (`2612.33470`), Erdos #550 (`2612.34365`), Erdos-Nesetril deg 4 (`2612.33441`), Fractal Uncertainty Principle (`2612.35433`), Frankl $k$-Sperner (`2612.34910`), Lev / Bollobas-Leader / Graver / Iitaka / Rognes counterexample, plus any verified new GitHub/Lean/erdosproblems.ai solves in `sweep2_out.txt` & `PASS1_HARVEST_SUMMARY.txt` (note crackpot/unverified claims like Twin Prime `2612.25640` honestly under Law 4 as `UNVERIFIED_CLAIM / NEEDS_SCREEN`, never as proven!).
   - **P1 (High-signal secondary math solves & counterexamples)**
   - **P2 (Tracked / lower priority / unverified preprint claims)**
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json` on the top 3-5 P0 items (strip domain labels first per Law 5) and record the top pillar hits cleanly.
4. Write:
   - `RECENT_MATH_SOLVES_INVENTORY.json` (structured array of all genuinely NEW unportalled solves with `id`, `source`, `date`, `title`, `url`, `tier`, `status_tag`, `erdos_collision`, `pillar_bridge`)
   - `RECENT_MATH_SOLVES_SWEEP.md` (crisp ranked markdown report: Executive Summary, Collision Check vs 14 Erdos Targets, Top P0 Table, P1 Table, GitHub/Lean/Formalized Solves Delta, Caution/Unverified Preprints, SOP-19 Interpose Hits, Recommended Top 3 Portals to Excavate Next)
   - `RECEIPT_LPI298_SWEEP.md` (<= 25 lines: SHA-256 of deliverables, exact counts `new_unportalled_total`, `p0_count`, `p1_count`, `erdos_collisions`, and top 8 P0 one-liners).
