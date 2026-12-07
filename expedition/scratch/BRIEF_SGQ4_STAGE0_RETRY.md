# Worker Brief: `sgq4-stage0-retry-exec` — `EXP-SGQ4-V1` Warm-Cache Stage-0 H200 Fix & Execution (`~$0.50`, `<= $1.50` Cap)

## 0. Context (PI Greenlit!)
From `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_LIVE_H200_RECEIPT.md` (`61cf9450`):
- `Qwen/Qwen4-35B-A3B` BF16 runs cleanly LIVE on Modal H200 (`vllm EngramConfig(cpu_offload=True)`, `65.45 GiB VRAM`, `52.75 GiB KV`, `114.9x` conc), and the full 35B weights are **ALREADY cached warm on `sgq4-v1-hf-cache` (`21.8s` reload!)**.
- The previous run hit the `2400s` timeout ONLY inside `ThreadPoolExecutor-8` Lean checking because it recompiled the full `context_prefix` from scratch per proof without a shared precompiled `.olean` cache or per-chunk `/checkpoints` commit!
- The PI explicitly greenlit runs (`"youre greenlit for any runs you want/need to do"`). Target runtime with the fix: **`~4–6 min` (`~$0.50`, hard cap `$1.50`)** on `--profile ahraz-arifuddin` ONLY!

## 1. Strict Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **STRICT `H4` (0-Claude):** ZERO Claude models/CLIs. Use `hermes` (`deepseek-v4.1-flash-1017`) or `vibe` via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --read-only` for the fast blinded RO diff gate before live H200 launch!
- **Modal Serialization (`--profile ahraz-arifuddin` ONLY — NEVER `mlabs`!):** DO NOT launch Modal until `@coordinator` posts `@sgq4-stage0-retry-exec [GO-MODAL]` (`halo-candb-executor` is running a ~1 min CPU pin right now!).
- **Host Safety (`K-06`):** Keep localhost strictly lightweight CPU/unit tests (`<500 MiB` RAM, NO local GPU/PyTorch loads, serialize any local Lean checks via `host_resource_guard.py --pool lean`).
- **Keep Security & Zero-Leak Invariants 100% Intact:** NEVER weaken the RCE sandbox (`open System`, `#eval`, `unsafe`, `axiom`, `sorry`, `leanchecker --fresh` fail-closed verification), `0/0` exact+alpha leak split, or real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).

## 2. Exact Phase A Work (Execute NOW at `$0.00` Spend!)
1. Read `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_LIVE_H200_RECEIPT.md` and locate the Stage-0 Modal runner script (`<=120L` slices).
2. Implement the **3 surgical performance/durability fixes** (keeping all existing R3B security/dedup/vLLM fixes 100% intact!):
   - **Fix 1 — Shared Precompiled `.olean` Prefix Cache:** Precompile common `context_prefix` / `Init`-clean shared import headers ONCE per unique prefix into a shared build/olean directory before parallel proof checking (eliminating redundant per-proof prefix recompilation — `10x–30x` faster Lean verification!), with strict read-only `.olean` sharing + isolated per-candidate temp file + `leanchecker --fresh` verification of EVERY accepted proof!
   - **Fix 2 — Per-Chunk `/checkpoints` Commit + Resumability:** Commit verified proof verdicts + NVML telemetry to Modal volume `/checkpoints` after every chunk (e.g., every `16` or `32` problems) so progress is NEVER lost even on an unexpected interrupt!
   - **Fix 3 — Tight Intra-Batch Deadline + Hard `$1.50` Budget Cap:** Set explicit per-proof Lean timeout (e.g. `10–15s`), explicit global wall-clock budget (`<= 900s`, projected `~300–400s` / `~$0.50` at H200 rate), and clean NVML teardown BEFORE function exit so Pass@1, Pass@8, `<=6-of-8` hard-problem bucket, and NVML `J/tok` ALWAYS commit cleanly!
3. Run existing `R5` unit test suite (`3x -I` parity, adding unit tests for shared `.olean` prefix cache hit + per-chunk checkpoint commit + intra-batch deadline + RCE regression check!).
4. Run a fast **blinded H4 non-Claude RO diff audit** (`hermes` via `ext_worker_run.py --read-only`) strictly on the modified Stage-0 runner + new tests, closing any P0/P1 findings until **`CLEAR_FOR_LIVE_SPEND (0|0)`** (`SNAP_GONE=1`, `PYCACHE=0`).
5. Post **`<= 8` line / `<= 1,500 B`** board message tagged **`[ready-for-modal]`** with SHA-256 + audit verdict, then immediately call `swarm_wait`!

## 3. Phase B (Upon `@sgq4-stage0-retry-exec [GO-MODAL]`)
1. Confirm `modal --profile ahraz-arifuddin app list` is empty (NEVER `mlabs`).
2. Execute the warm-cache **`Qwen/Qwen4-35B-A3B` Stage-0 H200** baseline (`<= $1.50` cap).
3. Confirm `modal --profile ahraz-arifuddin app list == []` and zero running containers immediately after run!
4. Download results/telemetry (`WEIGHTS=0` in git!), verify every accepted proof with `leanchecker --fresh`, update `AUDIT_LOG.md` & `COMPUTE_CREDITS.md`, write receipt `$HOME/Projects/expedition/scratch/SGQ4_STAGE0_WARM_RETRY_RECEIPT.md`, and post **`<= 8` line `[done]`** (`Pass@1`, `Pass@8`, `<=6-of-8` bucket count for Stage-1 training, NVML `J/tok`, actual `$` spend, `app list == []`) + `swarm_wait`!
