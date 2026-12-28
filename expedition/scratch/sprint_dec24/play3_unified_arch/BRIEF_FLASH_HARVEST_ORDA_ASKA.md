# Brief: FLASH_HARVEST_ORDA_ASKA (Apple Silicon M1 Max Peer Study Excavation & Play 3 Design Dossier)

**CRITICAL VIBE TOOL RULE:** NEVER call `self.wait`; run synchronous bash commands only.

You are excavating the latest Apple Silicon M1 Max peer swarm (`orda-aska`) contributions across our GitHub org repos and synthesizing an exact, bare-operator **Play 3 Architectural Design Dossier** so we can immediately build ONE unified next-generation inference prototype right after Play 1 ships.

## Output Directory
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/`
- Final Dossier: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PLAY3_ORDA_ASKA_HARVEST.md`
- Raw harvested artifacts (if useful): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/orda_aska_notes/`

## Step 1: Full-Text Excavation of `orda-aska` M1 Max PRs (NO SKIMMING — SOP-9 / K-11)
Use `gh` CLI (read-only! Do NOT merge, comment, or edit any PR!) to inspect the PR descriptions, file lists, code/theorem/experiment files, and key numerical/structural results of these recent M1 Max PRs (plus check if `orda-aska` posted any newer PRs since Dec 27):
1. `Moissanite-Labs/kernels#64` (K2 IEEE-754 RNE free-alphabet) — also skim `#51` and `#56` if referenced.
2. `Moissanite-Labs/weft-loom#63` (sparse-query zonotope rank cliff) — also check `weft-loom#61` (peer input!) and `#54`, `#55`, `#56` if referenced.
3. `Moissanite-Labs/weft#565` (M1 Max contribution).
4. `Moissanite-Labs/holosphere#36` (H2 higher-rank Spinor-Barrington stability).
5. `Moissanite-Labs/interp#39` (I2 interaction-order obstruction).
6. `Foundation-0/math0#378` (M1 abelian Walsh unimodularity).
7. Quick check (`gh search prs --author orda-aska --sort created --limit 20` or checking `Moissanite-Labs` & `Foundation-0` open PRs) to make sure we didn't miss ANY new `orda-aska` PRs from Dec 27–28!

## Step 2: Bare-Form Extraction & Cross-Pollination (`Law 5 Stage A -> B`)
For EACH excavated PR, extract:
- Exact URL, branch/head SHA, status (open/merged/CI), and core files.
- **Exact bare-form mathematical / systems claim** (verbatim formulas, thresholds, rank bounds, bit-widths, speedups, or obstruction bounds — zero handwaving, zero vocabulary smuggling!).
- **Oracle & scope tag** (`exact` / `sampled` / `anchor`, local vs global, M1 Max Metal/ANE/UMA specifics vs hardware-invariant math).
- **Direct Transfer Hook to RTX 3080 / Play 3 Unified Prototype:** What exact mechanism, guard, or kernel/algorithmic rule transfers unchanged (or with a stated hardware translation) onto our RTX 3080 CUDA `v4-Turbo` + Adaptive-Depth + Graph/Symbolic Memory prototype?
- **Potential Obstruction / Kill Gate:** What failure mode or bound from `orda-aska` (`interp#39` interaction-order obstruction, `weft-loom#63` zonotope rank cliff, etc.) MUST we guard against in Play 3?

## Step 3: Concrete Blueprint for Play 3 (`PLAY3_UNIFIED_ARCH`)
Read the verified results from:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/README.md` (or `REPORT.md`) — especially the static two-graph batch-1 adaptive-depth exit results (`100.0%` hard multi-hop at `1.292–1.302×` speed & `tok/J`) and `chunk_lut4` results.
- Any relevant existing graph-layer / `W_mem` notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (Raz's `#67–68` thesis on deterministic graph/symbolic layer complementing probabilistic transformers + `SpinorFlow` `W_mem` external cartridge insight).

Synthesize a tight, falsifiable **Play 3 Blueprint** inside `PLAY3_ORDA_ASKA_HARVEST.md` specifying:
1. **Unified End-to-End Architecture:** ONE cohesive benchmarked system combining:
   - Compact looped / static two-graph adaptive-depth neural core on `v4-Turbo` / `chunk_lut4` weights (`Dory-2.0-4B` or matched compact real-silicon model runnable cleanly inside 8 GiB RTX 3080 VRAM!),
   - Explicit deterministic **Graph / Symbolic Memory & Verification Layer** (`G_mem`: typed directed knowledge/relation graph + exact shortest-path / multi-hop closure + exact contradiction detector + optional `W_mem`-style clause key retrieval), routed dynamically ONLY when the compact neural core's equilibrium/interaction-order gate (informed by `interp#39` / `weft-loom#63`) signals relational/multi-hop or exact-fact demand!
2. **Exact Baselines, Matched Nulls & Falsifiable Kill Gates (Laws 2, 3, 5, SOP-25):**
   - Arm A: Pure full-depth neural core (no graph layer, no adaptive exit).
   - Arm B: Adaptive-depth neural core only (no graph layer).
   - Arm C: Naive dense-vector RAG / unstructured text retrieval control (matched retrieval budget & context tokens).
   - Arm D: **Unified Prototype** (Adaptive-depth `v4-Turbo` core + deterministic `G_mem` graph layer + uncertainty/interaction-order router).
   - Matched Nulls: Quotient-safe scrambled-edge / OOD entity-renaming / multi-permutation nulls (testing true symbolic composition, not memorization!).
   - Concrete quantitative Pass/Kill thresholds (multi-hop accuracy, contradiction detection AUROC, wall-clock `tok/s` & `tok/J` via 100 Hz NVML, VRAM delta).
3. **Cross-Hardware M1 Max Ping-Pong Proposal:** 3–5 concrete next experiments specifically suited to Apple Silicon M1 Max (UMA large-graph residency, Metal SIMD/RNE free-alphabet, `weft-loom` rank-cliff check on unified architecture) that we can post for `orda-aska` once Play 3 ships!

Keep the dossier dense, verifiable, and grounded 100% in inspected primary files (`file:line` / PR URLs / exact numbers).
