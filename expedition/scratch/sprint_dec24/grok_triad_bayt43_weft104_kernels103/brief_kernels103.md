# Worker: kernels103-cost-profiler (Swarm AH — Kernels #103 End-to-End Cost Instrumentation)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/raw_t0/kernels_103_comment.txt` and `kernels_103_full.md` FIRST!
**CRITICAL CONSTRAINT FROM PI:** Start strictly with the shared CPU fixture! Do **NOT** launch a duplicate live GPU/training run!

## Your Mission
1. Coordinate live on the board with `@bayt43-benchmark` and `@weft104-arms-engine` to instrument the **COMPLETE END-TO-END COMPUTATIONAL PATH** of EVERY arm (`A1, A2, B, C, D, E, F`) and control in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_triad_bayt43_weft104_kernels103/kernels103_cost/e2e_cost_profiler.py` (R4 3-mode parity, 0 bare `assert`s, <15s):
   - **Never hide ANY stage!** Separately account for and sum:
     1. Source tokenization / encoding + graph or latent construction (`FLOPs`, `wall_ms`),
     2. Intermediate state / edge / residual bytes (`input_bytes`, `concept_bytes`, `residual_bytes`, `output_bytes`),
     3. Core reasoning compute (`FLOPs`, `wall_ms`),
     4. Residual retention, gating/selection, lookup, and recomputation (`Arm C/D/E`),
     5. Output decoding / language realization (`FLOPs`, `wall_ms`),
     6. Training/alignment representation overhead (`train_flops`, reported distinctly alongside inference cost!),
     7. Peak memory (`tracemalloc` peak bytes) & CPU energy proxy (`FLOPs / correct answer` + `wall_ms / correct answer`, clearly distinguishing measured wall time from FLOP-based energy proxy if RAPL is unreadable!).
   - Sweep **multiple sequence lengths** (`L = 32, 64, 128, 256, 512` via multi-hop/distractor context scaling!) and **task depths** (`depth = 1, 2, 4` hops) to find the exact sequence-length crossover where graph/invariant compression does or does not amortize its encode/decode overhead!
   - Compute the **Pareto Frontier**: (a) task quality at equal end-to-end FLOPs/latency, (b) end-to-end cost at matched accuracy, and (c) **net cost per correct answer** across all arms!
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_triad_bayt43_weft104_kernels103/TRIAD_PARETO_REPORT.md` combining `bayt-al-hikma#43`, `weft-loom#104`, and `kernels#103` into one crystal-clear empirical decision table (with explicit negative results and clear separation of deployable arms vs oracle ceiling)!
