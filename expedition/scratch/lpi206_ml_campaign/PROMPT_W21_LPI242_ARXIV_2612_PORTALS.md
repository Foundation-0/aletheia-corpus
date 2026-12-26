# Task: `LPI-242` — Full-Text `K-11` Excavation, `SOP-18`/`SOP-19` & `LPI-239` Transfer Audit of `arXiv:2612.21913v1` and `arXiv:2612.30931v1`

## Objective
Excavate BOTH arXiv HTML papers at FULL depth (`K-11` — read full text, theorems, algorithms, equations, experiments, limitations, and ALL outbound GitHub/HF/code links, NEVER skim abstracts alone!) and extract exact `Law 5` (`Stage A -> Stage B`) operator transfers and obstructions for **`LPI-239`** (our from-scratch bare-metal C++20 spherical-resolvent relaminarizing diffusion architecture) as well as our broader ML and math pillars.

## Targets
1. **`https://arxiv.org/html/2612.21913v1`**
2. **`https://arxiv.org/html/2612.30931v1`**

## Required Steps
1. **Fetch full HTML** (or PDF/arXiv source if HTML is unavailable) into `/tmp/lpi242/` and extract:
   - Exact title, authors, submission date, categories, main theorems/equations, algorithmic pseudocode, architectures, experimental baselines, key quantitative results, and explicit limitations/failure modes.
2. **`SOP-18` / `SOP-9` / `SOP-10` Outbound Link Excavation:**
   - Extract ALL outbound public GitHub, Hugging Face, project page, or dataset links in both papers.
   - For any linked public GitHub repo: record pinned commit SHA, license, branches, open PRs, and inspect core implementation files (`--depth 1` in `/tmp/lpi242/`).
   - For any linked public HF model/dataset: inspect metadata/size/license via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (ZERO full downloads!).
3. **`SOP-19` Turn-0 Domain-Stripped Interposition:**
   - Strip domain labels (`Stage A`) to raw primitives and run:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json > /tmp/lpi242/interpose_<id>.json`
   - Record exact pillar hits, scores, AND Law-5 mathematical obstructions (zero vocabulary smuggling!).
4. **`LPI-239` & Cross-Pillar Transfer Audit:**
   - Check directly against our `LPI-239` bare-metal C++20 diffusion architecture primitives (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_PRIMITIVES_DOSSIER.md`, headings/key subsystems): does either paper unlock a concrete operator, training law, codec boundary, kernel optimization, or exact falsifier for `LPI-239` Stage-2 Round 2 (`mistral-5-0-flash`) / Stage-3 C++20 build?
   - Also check transfer into `math0`, `interp`, `quant`/`kernels`, and `diffusion` (Paper 3 v2).
5. **Do NOT edit `cartography/frontier_portals.md` concurrently** (another worker `task-73201` may append to it right now — instead include a ready-to-append markdown block at the end of your report so the coordinator appends cleanly with zero merge collision!).
6. Clean up `/tmp/lpi242` before finishing.
7. **ZERO em dashes (`—`)** anywhere in your report.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI242_ARXIV_2612_PORTALS.md` containing:
1. Full structured dossier for `arXiv:2612.21913v1` (title, authors, exact equations/algorithms, empirical results, outbound links/repos, `SOP-19` hits, `Stage A -> Stage B` transfers & obstructions).
2. Full structured dossier for `arXiv:2612.30931v1` (same rigor).
3. Direct actionable recommendations for **`LPI-239` Stage-2 Round 2 / Stage-3 C++20** and Paper 3 v2 (plus any math/interp/quant transfers).
4. Ready-to-append `frontier_portals.md` entries (with placeholder IDs `[NEXT_ID_1]` / `[NEXT_ID_2]`, zero em dashes).
