# VIBE-NANO-PORTALS-DEC30-HARVEST — Lossless T0 Harvest, SOP-9/10/18/19 Interposition

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portals_dec30_chiasm_grqc`
Create the directory if needed. Do NOT edit git repos or push anything; read-only harvest + local scratch artifacts only.

## Target Portals (Batch `LPI-432`)
1. `https://github.com/openevidence/chiasm`
2. `https://github.com/lukehutch/gr-qc`
3. `https://arxiv.org/html/2612.39689v1` (also inspect existing entry around line 7187 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and compare for any missed equations/theorems/links!)

## Mandatory Tasks (Strict Lossless T0 — Zero Skimming)
1. **Portal 1: `openevidence/chiasm`**
   - Fetch repo metadata, README, full file tree (recursive), key source/spec/doc files (save raw text to `RAW_CHIASM.md` with SHA-256).
   - **SOP-9:** Enumerate ALL non-`main` branches and ALL open PRs (titles, diffs/summaries vs default branch) using `gh api`.
   - **SOP-10 Author-Graph:** Enumerate ALL public repos (`isPrivate==false`) under `openevidence` (name, description, updated_at, primary language, stars), noting what is new or updated since `openevidence/meridian`.
   - **SOP-18 Nested Links:** Record outbound paper/spec/repo links (depth 1 -> 2, public-only, zero CAPTCHA).
2. **Portal 2: `lukehutch/gr-qc`**
   - Fetch repo metadata, README, full file tree (recursive), key manuscripts/code/scripts/verification files (save raw text/extracts to `RAW_GR_QC.md` with SHA-256).
   - **SOP-9:** Enumerate ALL non-`main` branches and ALL open PRs using `gh api`.
   - **SOP-10 Author-Graph:** Enumerate ALL public repos under `lukehutch` (especially math/physics/CS/graph/inference repos).
   - **SOP-18 Nested Links:** Record outbound arXiv/Zenodo/paper/repo links.
3. **Portal 3: `https://arxiv.org/html/2612.39689v1`**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` around `2612.39689` (and any existing raw file in `scratch/`).
   - Fetch `https://arxiv.org/html/2612.39689v1` (or abstract/full HTML text if not already saved locally) to `RAW_2612_39689.md` with SHA-256. Confirm exact title, authors, main theorems/operators/claims, and WHY the PI may have paired it specifically with `openevidence/chiasm` and `lukehutch/gr-qc`!
4. **SOP-19 Turn-0 Domain-Stripped Interposition**
   - Strip domain jargon (Stage A -> Stage B bare mathematical/computational operators) for each of the 3 portals.
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare operators + summary>" --json`
     for each of the 3 portals and save combined output to `INTERPOSE_HITS.json`.
   - Explicitly map potential exact-operator convergences & obstructions across:
     - `Foundation-0/{continuum,physics0,gravity}` + `orda-aska` `#101/#102/#104/#106`
     - `Foundation-0/{math0,quotient-lp-bounds,incentre-lattices,point-charges}`
     - `Moissanite-Labs/{kernels#103,weft-loom,holosphere}`
     - `aletheia` verification / `Bayt al-Hikma`
     - AND pairwise cross-pollination among `(2612.39689v1, openevidence/chiasm, lukehutch/gr-qc)`!
5. **Ledger State Check (Read-Only)**
   - Report the highest `LPI-###` ID currently in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and the current open WIP count in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
6. **Final Compact Deliverable**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portals_dec30_chiasm_grqc/PORTALS_DEC30_DIGEST.md` (`<= 90 lines`, dense, factual, exact SHA-256s, exact branch/PR counts, top SOP-10 sibling repos, exact bare operators for all 3 portals, top SOP-19 pillar hits, and recommended next-action steelman experiments + `H4` classification for each: pure-math/physics vs ML/inference!).
   - Write `MANIFEST.json` with SHA-256s of all raw files saved.
