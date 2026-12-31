# Portal Harvest & SOP-9/18/19 Excavation: `Foundation-0/n0sys` (Issue #1) & `weft-loom` (#96)

You are performing a lossless, T0-verbatim portal harvest and initial Turn-0 bare-operator analysis (`SOP-9`, `SOP-18`, `SOP-19`) for two new team brainstorming portals flagged by the PI.

## Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/`

## Mandatory Excavation Steps
1. **Portal 1 — `Foundation-0/n0sys` + Issue `#1`:**
   - Fetch repo metadata, branches (`gh api repos/Foundation-0/n0sys/branches`), open/closed PRs (`gh api repos/Foundation-0/n0sys/pulls?state=all`), full file tree (`git ls-tree` or `gh api .../git/trees/HEAD?recursive=1`), and key files (`README.md`, code/docs) — clone into `./clones/n0sys` if small/clean.
   - Fetch **`Foundation-0/n0sys` issue `#1` AND EVERY SINGLE COMMENT VERBATIM** (`gh api repos/Foundation-0/n0sys/issues/1` and `gh api repos/Foundation-0/n0sys/issues/1/comments --paginate`) and save raw JSON to `./raw_n0sys_issue1.json` and `./raw_n0sys_issue1_comments.json`! Also list any other issues (`issues?state=all`).
   - Follow any outbound GitHub/arXiv/doc links cited inside `n0sys` or issue `#1` (`depth 1`, public-only, cycle-safe, `SOP-18`).

2. **Portal 2 — `weft-loom` `#96` (Inference Architecture Ideas):**
   - Locate the canonical `weft-loom` repo across our orgs (`siliconcordat/weft-loom`, `Moissanite-Labs/weft-loom`, `aska-physical/weft-loom`, `Foundation-0/weft-loom` — check `siliconcordat/weft-loom` first).
   - Fetch **`#96` (issue OR PR) AND EVERY SINGLE COMMENT + REVIEW COMMENT + DIFF/FILES (if PR) VERBATIM** via `gh api` (`--paginate`), saving raw JSON to `./raw_weft96.json` and `./raw_weft96_comments.json`!
   - Also check non-main branches and recent open PRs/issues (`#90..#100`) on `weft-loom` for immediate context (`SOP-9`).
   - Follow any linked repos/issues/papers cited inside `#96` (`depth 1`, public-only).

3. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip vocabulary labels from BOTH portals down to bare mathematical/systems operators (e.g., graph/state-transition/memory/orchestration/verification/scheduling primitives).
   - Run `$HOME/Projects/expedition/tools/portal_ingest_interpose.py` on a clean summary of each portal (if available; check `--help` first, pass `--title ... --text ... --json`) and record top cross-pillar hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`, `mistral-vibe-swarm`).

4. **Write Complete Lossless Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/LPI436_PORTAL_HARVEST_REPORT.md` containing:
     - Exact metadata (commit SHAs, branches, PRs, issue/comment counts, authors, timestamps) for BOTH `Foundation-0/n0sys` (#1) and `weft-loom#96`.
     - Lossless breakdown of EVERY concrete proposal, mechanism, architecture idea, and open question in `n0sys#1` (research tooling) and `weft-loom#96` (inference architecture) — ZERO skimming, every author's points preserved!
     - Concrete falsifiable steelman hypotheses + exact-operator comparison with our active work (`ASTRA-75`/`ASTRA-76` `kernels#103`, `kernels#111` DAWG, `kernels#112` `SYMCANCEL-PROV-GRAPH`, `siliconcordat/mistral-vibe-swarm`, `aletheia` tooling).
     - Recommended highest-EV next strikes (splitting research tooling -> `n0sys` / `mistral-vibe-swarm` vs inference architecture -> `ASTRA-77` / `weft-loom` / `kernels#103`).
   - Do NOT make any external writes/PRs/comments; read-only harvest only!
