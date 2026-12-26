# LPI-296 Portal Excavation & ML Convergence Interposition: `ParkingSoman/Cale_Experimentation` (`feat/qwen4-35b-bookmark-core`)

## Objective
Excavate `https://github.com/ParkingSoman/Cale_Experimentation/tree/feat/qwen4-35b-bookmark-core` thoroughly (with SOP-9 full-branch/PR excavation, SOP-10 author-graph expansion, and SOP-19 domain-stripped interposition), and answer the PI's exact question:
> *"https://github.com/ParkingSoman/Cale_Experimentation/tree/feat/qwen4-35b-bookmark-core isnt this very similar to what we found this week?? if you cant find it from our latest ML run send back a subq retroactive check"*

All outputs go in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/`.

## Step 1: Full-Branch, PR & Author-Graph Excavation (SOP-9 + SOP-10)
1. Clone or fetch via `gh api` / `git clone --depth 1` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/cale_repo` (check branch `feat/qwen4-35b-bookmark-core` AND list ALL non-`main` branches, ALL open/closed PRs, and commit history on `feat/qwen4-35b-bookmark-core`!).
2. Enumerate `ParkingSoman`'s public GitHub repos (`gh api users/ParkingSoman/repos?per_page=50 --jq '.[] | select(.private==false)'`) for adjacent tools/repos/datasets (`SOP-10`).
3. Read ALL key code, README, benchmark, and config files on `feat/qwen4-35b-bookmark-core` (and any closely related branches in `Cale_Experimentation`) — NO skimming! Extract:
   - Exact mathematical / algorithmic mechanism of `bookmark-core` on `Qwen4-35B` (or Qwen3.5/Qwen4-35B-A3B? Verify exact model architecture, exact tensor shapes, exact attention/KV/memory/routing/checkpoint/anchor/bookmark operator, exact equations, exact measured speedups/PPL/accuracy/memory savings, and failure modes!).
   - Exact license & codebase provenance.

## Step 2: Turn-0 Domain-Stripped Interposition (SOP-19) & Local ML-Run Cross-Check
1. Strip labels (`Stage A -> Stage B`, Law 5) to the bare mathematical/systems operator of `bookmark-core`.
2. Run our RAG interposition tool:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
     --title "ParkingSoman Cale_Experimentation qwen4-35b-bookmark-core" \
     --text "<concise bare-operator summary of bookmark-core>" \
     --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/interpose_hits.json
   ```
3. Search ALL our recent ML / inference / quantization / attention / memory / KV / routing / diffusion / C++ runs from this week across:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` (search for recent ML/inference/KV/bookmark/anchor/routing/SiliQuant/HoloSphere/Weft/MemoryMosaics/Strata/Qwen4/Nemotron/Cascade directories from Dec 15-22, 2026!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/siliquant/`, `[REDACTED_SECRET:unix_home_path]/Projects/holosphere/`, `[REDACTED_SECRET:unix_home_path]/Projects/weft/`, `[REDACTED_SECRET:unix_home_path]/Projects/silikernels/`, `[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp/` (if present on disk — check `ls [REDACTED_SECRET:unix_home_path]/Projects/`).
4. Compare **exact operator vs exact operator** (Law 5 — ZERO forced analogies!):
   - Identify WHICH exact findings/experiments from our recent ML work match `bookmark-core` structurally (e.g., anchor/sink/bookmark routing, low-rank/residual KV compression, MemoryMosaics / Strata / externalized memory / sparse-MoE or hybrid-SSM/DeltaNet + attention gating, PC-WSC/damping, etc.), WITH exact file paths, commits/PRs, and equations!
   - Identify exact **differences / non-overlaps / obstructions** where `bookmark-core` diverges from or extends what we already found (or where our work improves on `bookmark-core`!).
   - Decide honestly:
     - `NEEDS_SAVANT15_RETRO_CHECK: NO` (if we cleanly pinned the exact matching ML runs & notes from our local workspace/corpus with concrete file+line evidence!), OR
     - `NEEDS_SAVANT15_RETRO_CHECK: YES` (if the PI's suspected convergence points to older/scattered session logs or unindexed repos where a 4M-context `subquadratic/subq-savant-1.5` retroactive sweep over `expedition/` + session records + `aletheia-corpus` is genuinely needed — and specify the exact target paths/keywords for Savant-1.5!).

## Step 3: Deliverables
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/CALE_BOOKMARK_EXCAVATION.md`:
   - Full SOP-9 (branches/PRs) & SOP-10 (author repos) inventory.
   - Exact code-level dissection of `feat/qwen4-35b-bookmark-core` (files, lines, exact operator equations, exact benchmarks).
   - SOP-19 RAG hits + direct Law-5 operator-by-operator comparison with our recent ML work (exact matches, exact deltas, exact transfer/braid unlock if any!).
   - Explicit `NEEDS_SAVANT15_RETRO_CHECK: YES|NO` recommendation with concrete evidence.
2. Delete any cloned repo temp copy if huge (or keep clean; note size).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/RECEIPT_LPI296_CALE.md` (`<=20` lines) with:
   - Exact branch/PR/author-repo counts
   - 3-line exact mathematical/algorithmic summary of `bookmark-core`
   - Closest exact matches found in our recent ML work (with file paths) + exact divergence
   - `NEEDS_SAVANT15_RETRO_CHECK: YES|NO` + exact rationale
   - SHA-256 of `CALE_BOOKMARK_EXCAVATION.md`.
