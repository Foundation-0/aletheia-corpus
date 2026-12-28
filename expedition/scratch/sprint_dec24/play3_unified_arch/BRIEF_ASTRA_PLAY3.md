# Brief: ASTRA_PLAY3_UNIFIED_ARCH (Unified Adaptive-Depth v4-Turbo + Deterministic Graph/Symbolic Memory Layer + M1 Max Invariants)

You are designing, implementing, and benchmarking **Play 3** (`PLAY3_UNIFIED_ARCH`) on our real NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM, SM 86): **ONE unified, end-to-end next-generation inference prototype** that fuses our real-silicon verified winners with `orda-aska`'s latest Apple Silicon M1 Max algebraic invariants.

## Workspace & Output Root
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/`
- Ship-ready zero-weights deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/deliverable/`
- Main report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/ASTRA_PLAY3_REPORT.md`
- **WEIGHTS=0 RULE:** NEVER store model weight binaries (`.safetensors`, `.bin`, `.pt`, `.gguf`, `.npz`) inside `deliverable/` or `$HOME/Projects/expedition/`. Load the live published `Dory-2.0-4B` checkpoint strictly read-only from `$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/`.
- **STRICT HYGIENE:** Zero `[REDACTED_SECRET:unix_home_path]` paths in `deliverable/` files. Zero secrets. Zero internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `GPU_STRIKE*`, `LPI-*`, `PLAY3`, `#45xx`) in `deliverable/README.md`, `deliverable/RESULTS.md`, and `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md`. Zero em dashes (`—`) in all public `.md` files.

## Required Primary Reading First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PLAY3_ORDA_ASKA_HARVEST.md` (all 6 `orda-aska` M1 Max PR extractions + own-org `weft-loom#61/#66/#68/#73` predecessors + Section 3 blueprint & kill gates!).
2. `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/` (our live published `v4-Turbo` `chunk_lut4_gemv.cu` + Suffix-PLD runtime!).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/` (our verified static two-graph batch-1 adaptive-depth looped core code & results!).
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory writing discipline for `deliverable/README.md` and `deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md`; verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`).

## Architecture & Scientific Mandate (NO Toy Demos — Real Unified Silicon!)

Build ONE cohesive Python + CUDA package inside `deliverable/src/` (e.g., `unified_graph_engine/`) that cleanly unifies:
1. **Live Quantized Neural Fast-Path (`Dory-2.0-4B` `SphereMap v4-Turbo` + Zero-Weight Suffix-PLD):**
   - Directly uses the verified `chunk_lut4_gemv.cu` CUDA-graph runtime from `$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/` (0 B core weight bloat!).
2. **Explicit Deterministic Graph / Symbolic Memory & Verification Layer (`G_mem` + `W_mem`):**
   - Exact typed directed relational store `(head, relation, tail, polarity, epoch)` with:
     - Exact shortest-path & bounded-hop relational composition (`k = 1..6` hops),
     - Exact **consistency / contradiction certificate** $C(G) = 0$ (detects direct polarity conflicts, functional-relation conflicts, anti-symmetric/ordering cycles, and dynamic edit conflicts with exact minimal witness path!),
     - Exact incremental edit verification tracking **`weft#565` corridor budget** $\min(b, h)$,
     - Compact **`W_mem`-style clause/entity hash-key cartridge** (zero core parameter bloat, strictly `<= 512 MiB` VRAM/RAM delta, supports live dynamic edge updates without touching neural weights!).
3. **Interaction-Order & Equilibrium Router (`interp#39` + Uncertainty Gate):**
   - Lightweight deterministic + neural-telemetry router that inspects incoming queries / decode checkpoints:
     - On non-relational prose / code / single-step generation -> stays on **pure `v4-Turbo` (+ Suffix-PLD) fast-path** (near-zero routing latency, zero accuracy regression!).
     - On multi-hop relational composition ($k \ge 2..5$), OOD unseen entity IDs, or multi-fact consistency / contradiction queries (where `interp#39` proves bounded-order probabilistic arrays face an exact representation obstruction) -> dispatches to **`G_mem` deterministic closure + exact witness certificate**, feeding grounded symbolic proof/answer tokens into the `v4-Turbo` verifier/generator!
4. **Adaptive-Depth Looped Core Integration (`GPU_STRIKE10` static two-graph batch-1 exit + `G_mem`):**
   - Wire the verified adaptive-depth looped core directly to the exact same `G_mem` layer & interaction-order router so BOTH a real 4B LLM (`Dory-2.0-4B` `v4-Turbo`) AND a compact looped adaptive-depth core are benchmarked end-to-end on real RTX 3080 CUDA silicon!

## Two Rigorous Real-Silicon Benchmark Suites (Wrapped in `host_resource_guard.py`)

Execute ALL GPU runs via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in:
`time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 2400 -- ...`
Record real **100 Hz NVML steady-state telemetry** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, sample rate Hz, max sample gap ms `< 50 ms`, `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`) and verify clean teardown (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).

### Suite 1: End-to-End 4B Hybrid Architecture Benchmark (`Dory-2.0-4B` `v4-Turbo` on RTX 3080)
Construct a **strictly held-out, deterministic-seed, reproducible mixed workload** covering 4 regimes:
- **(R1) Hard Multi-Hop OOD Relational Chains (`k = 2, 3, 4, 5` hops)** using synthetic unseen alphanumeric entity IDs (impossible to memorize parametrically!) with distractor triples.
- **(R2) Multi-Fact Contradiction & Consistency Traps** (balanced consistent vs subtle 2–4 hop inconsistent knowledge graphs: functional conflicts, mutual exclusion, cycle contradictions) -> measure exact Contradiction Detection AUROC & F1.
- **(R3) Dynamic Live-Fact Update / Edit Corridor** (update a subset of edges mid-stream WITHOUT changing model weights and re-query dependent chains) -> measure post-edit accuracy + `weft#565` corridor edit cost.
- **(R4) Everyday Non-Relational Prose & Code Prompts** -> prove the router incurs negligible overhead and preserves bit-exact parity when `G_mem` is not triggered!

Compare **4 Arms + 3 Quotient-Safe Matched Nulls** on the EXACT SAME prompts & hardware:
- **Arm A:** Pure `Dory-2.0-4B` `v4-Turbo` (full context prompt, no graph layer).
- **Arm B:** `Dory-2.0-4B` `v4-Turbo` + Zero-Weight Suffix-PLD (no graph layer).
- **Arm C (Matched Retrieval Control):** `Dory-2.0-4B` `v4-Turbo` + Naive dense/lexical unstructured RAG (strictly matched retrieved token budget!).
- **Arm D (Play 3 Unified Prototype):** `Dory-2.0-4B` `v4-Turbo` (+ Suffix-PLD) + Interaction-Order Router + Deterministic `G_mem` + Contradiction Certificate!
- **Matched Nulls (frozen weights, SOP-25):**
  1. **Scrambled-Edge Null (`n = 5` independent degree-preserving random rewirings, report mean ± std)** — tests whether gains come from exact symbolic graph structure vs prompt scaffolding!
  2. **OOD Entity-Renaming Null** — freshly permuted unseen entity identifiers at test time!
  3. **Random-Route Null** — matched dispatch fraction with random routing instead of interaction-order routing!

### Suite 2: Unified Adaptive-Depth Core + All 5 `orda-aska` M1 Max Algebraic Probes on RTX 3080
1. **Adaptive-Depth Looped Core + `G_mem` (`GPU_STRIKE10` static two-graph batch-1 exit):** Benchmark Arms A (full-depth 4-pass), B (adaptive exit only), D (adaptive exit + `G_mem` router), and Scrambled-Edge Null (`n=5`) on hard multi-hop + swap-gate composition (`holosphere#36` refresh-index 4 vs 5 pass floor!), measuring accuracy, `tok/s`, `tok/J` (100 Hz NVML), and early-exit rate.
2. **`kernels#64` RNE Free-Alphabet Audit** on the ACTUAL live `Dory-2.0-4B` `SphereMap v4` LUT4 codebooks: check every codebook against all 17 forbidden patterns (`F1–F10` up, `N1–N7` down) and report exact pass/fail counts honestly!
3. **`weft-loom#63` Zonotope Rank-Cliff Empirical Stress Test** on `G_mem` relation matrix compression across ranks `r = d-1, d-2, ..., 1` vs proven `d-r` / `d-r+1` cliff bounds!
4. **`math0#378` Walsh Unimodularity Check** on the exact integer graph adjacency encoding used by `G_mem` (verifying zero rounding distortion on exact integer path/incidence operations!).
5. **`interp#39` Interaction-Order Cliff Curve** across hop order `k = 1, 2, 3, 4, 5` comparing Arm A/B/C neural decay vs Arm D `G_mem` flat exactness and router trigger rate!

## Honest Preregistered Pass/Kill Evaluation (`PLAY3_ORDA_ASKA_HARVEST.md §3.2`)
Evaluate EVERY threshold honestly in `RESULTS.md` and `ASTRA_PLAY3_REPORT.md` (PASS / PARTIAL / KILLED — zero post-hoc threshold moving!):
- Multi-hop OOD accuracy (`3–4` hop): Pass if `Arm D >= 99.0%` AND `>= Arm B + 5 pp` (Kill `< Arm B + 2 pp`)
- Contradiction detection AUROC: Pass `>= 0.995` (Kill `< 0.98`)
- Wall-clock `tok/s` on mixed workload (100 Hz NVML): Pass `Arm D >= 0.95× Arm B` (Kill `< 0.80× Arm B`)
- Energy efficiency `tok/J` (100 Hz NVML): Pass `Arm D >= 1.0× Arm B` (Kill `< 0.85× Arm B`)
- `G_mem` VRAM delta: Pass `<= 512 MiB` (Kill `> 1 GiB`)
- Scrambled-edge null gap (`n=5` mean): Pass `>= 10 pp` multi-hop gap (Kill `< 3 pp`)
- Rank-cliff stress (`weft-loom#63`) & RNE alphabet safety (`kernels#64`): exact reported outcomes!

## Deliverables Required
1. Clean, self-contained zero-weights repo deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/deliverable/`:
   - `src/` (modular unified runtime + `G_mem` + router + `orda-aska` algebraic verifiers + benchmark runners)
   - `tests/` (CPU-only exact-integer & unit tests passing 100% under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s in `src/`)
   - `results/` (all JSON metrics, 100 Hz NVML traces, null distributions, exact-verifier receipts)
   - `README.md` & `RESULTS.md` (strictly `apros --dupes --strict` `0/0`, verbatim uncontrolled-laptop energy disclaimer, ZERO internal IDs/host paths/em dashes)
   - `M1_MAX_CONVERGENCE_DIRECTIVE.md` (crisp, concrete, `apros 0/0` GitHub guidance post for the Apple Silicon M1 Max peer swarm `orda-aska` referencing our actual Play 3 RTX 3080 measurements and proposing the exact 5 cross-silicon follow-ups to ping-pong!)
   - `SHA256SUMS` covering every file in `deliverable/` (`sha256sum -c SHA256SUMS` 100% PASS, `WEIGHTS=0`, `0` `__pycache__`).
2. Complete internal summary report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/ASTRA_PLAY3_REPORT.md` including exact preregistered scorecard, target org repo recommendation (e.g., `Moissanite-Labs/weft-loom` or `Moissanite-Labs/kernels`), and exact proposed PR body path (`PR_BODY.md` passing `apros 0/0`).
