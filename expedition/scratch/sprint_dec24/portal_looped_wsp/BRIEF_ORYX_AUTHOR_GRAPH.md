# Author-Graph Excavation Brief — `mbzuai-oryx` / `ahmedheakl` / `amshaker` Sibling Repos (`LPI-363b`)

**STRICT H4 / ZERO LOCAL GPU / ZERO CLAUDE:** Zero Claude usage. Zero local CUDA. Do NOT touch `chabi/`. Do NOT open any external GitHub issues/PRs yet. Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/`.

## Target Repos (from `portal_looped_wsp/FINDINGS.md` & `EXCAVATION_REPORT.md`)
1. `https://github.com/ahmedheakl/CASS` (MIT)
2. `https://github.com/ahmedheakl/Guaranteed-Guess` (MIT)
3. `https://github.com/mbzuai-oryx/S2-JEPA` (Apache-2.0)
4. `https://github.com/amshaker/GroupMamba` (MIT)
5. Brief metadata/concept check ONLY on `https://github.com/ahmedheakl/VQS` (NO LICENSE -> DO NOT clone/copy code; inspect README/concept via `gh api` only and record quarantine note!).

## Tasks (SOP-9, SOP-10, SOP-18, SOP-19, SOP-23)
1. For each of the 4 MIT/Apache-2.0 repos (`CASS`, `Guaranteed-Guess`, `S2-JEPA`, `GroupMamba`):
   - Check size, branches, open PRs, recent commits, paper links, and actual core implementation files (`K-11` anti-skim: read the actual code/math, NOT just README!).
   - Strip labels to bare mathematical operators (Stage A -> Stage B) and run `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py` on the combined author-graph bare operators!
   - Identify concrete, exact-operator convergences with our active ML & math stacks:
     - `GroupMamba` <-> our `Dory 2.0 4B` (Mamba-2 hybrid!), `KH + QC-5` residual gauge, and `Moissanite-Labs/kernels`
     - `Guaranteed-Guess` <-> our `CrystalSpec v7` / speculative decoding / `Inkling-2-Mini` / `Moissanite-Labs/kernels#40`
     - `CASS` & `S2-JEPA` <-> our `weft#557/#560` ($\mathbb{H}^3$ ball, `M3` memory edit, contracting attractors), `SiliQuant`, and `math0`
   - Flag any real reproducible bugs, edge-case guards, or high-value contribution opportunities (`SOP-23`).
2. Append concise portal entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (continuing from `#810`) and update `LPI-363` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`.
3. Write detailed report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/AUTHOR_GRAPH_REPORT.md` and compact `FINDINGS.md` (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_looped_wsp/author_graph/FINDINGS.md`.
4. Post `<= 8L` (`<= 1,500 B`) `[done]` to the board with `FINDINGS.md` path, SHA-256, top convergences, and top contribution targets, then call `swarm_wait`.
