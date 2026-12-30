# Door 45 (ULTRA Frontier ML / Systems — SOP-25 Inversion of Door 40): Crossing the L2-Cache Scale Wall & Solving the Metric-vs-Symbolic Routing Split for Next-Gen Braided Inference (Ready for Live RTX 3080)

## Context: Exact Empirical Truth from Door 40 Live RTX 3080 (`183.4s`, audited `2362e84a`)
In Door 40 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door40_braided_nextgen_arch/`), we ran a rigorous 6-gate preregistered live RTX 3080 (`SM_86`, 8 GiB VRAM) benchmark braiding `Kalman_CSp1_Adjoint` + `Zorn 8D + LUT4` (`zorn_q`) + `rank_bmm` + `GraphSidecar`. Live silicon cleanly separated genuine structural breakthroughs from two exact hardware/algorithmic obstructions (SOP-25):

### What WON on Live RTX 3080 Silicon (`KG-2 PASS`, `KG-4 PASS`, `micro_survived: true`)
1. **Exact Mixed-Precision Algebraic Boundary:**
   - FP32 `Kalman_CSp1_Adjoint` hits **`100.0%` (`576/576`) `2T` accuracy across all 3 seeds at `L=256, 1024`** and **`0.0000 bpb` drift** (`2.9436 bpb` vs RoPE `4.2188 bpb`, `+0.9361` drift).
   - **`Kalman_FFN_Output_Q`** (FP32 quaternion transport + `Zorn 8D + LUT4` on FFN/output ONLY) preserves **`100.0%` `2T` accuracy across all 3 seeds** and **`0.0000 bpb` drift** (`2.9528 bpb`, `+0.0092 bpb`), `destructive: false`!
   - Quantizing quaternion transport or Kalman gates (`Kalman_All_Q` / `Kalman_Gates_Q` / `Kalman_Transport_Q`) triggers catastrophic destructive interference (`100% -> 27.8%` on `2T`, losing `416/576` hits!).
2. **Core Cached Decode & Standalone Kernels:**
   - FP32 `Kalman_CSp1_Adjoint` core beats RoPE by **`1.47x` (`L=256`), `1.51x` (`L=1024`), `1.63x` (`L=2048`)** on cached decode.
   - `zorn_q` beats `dense_q_core` by **`1.5857x`** at `m=1` (`1.1202x` at `m=16`) when matrices spill L2 cache!

### What TRIPPED on Live RTX 3080 Silicon — and WHY (The Two Exact Obstructions You Must Invert!)
1. **Obstruction 1 — The L2-Cache Crossover Scale Wall (`KG-1`, `KG-3`):**
   - At toy width `d = 256`, the entire FFN/output weight matrix (~64–256 KB) sits inside the RTX 3080's `4 MiB` L2 cache! Calling a separate Triton `zorn_q` kernel per linear layer from Python paid Python + Triton launch overhead (`~20-40 us` per layer) AND competed against L2-resident cuBLAS FP16/FP32, dropping end-to-end cached decode to `0.47x` incremental (`0.77x` joint) even though `zorn_q` wins **`1.59x–2.14x`** at real LLM width (`d = 2048..4096`) where weights spill L2 into GDDR6X!
2. **Obstruction 2 — Metric Surprise vs. Symbolic Trigger Split (`KG-6`):**
   - Naive scalar Riccati innovation routing (`|innovation| > tau`) detects *statistical/metric* surprise, NOT *symbolic deterministic* task syntax (scoring only `+1..+5` hits over RoPE on the graph suite), whereas exact typed graph execution scores **`280/280` (`100%`)** with **`0/280`** matched-twin swap leakage!

## Your Mission (Door 45 — Build the Genuine `6/6` RTX 3080 Winner!)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door40_braided_nextgen_arch/` (`DOOR40_BRAIDED_NEXTGEN_ARCH_REPORT.md`, `gpu/STAGE1_VERDICT.json`, `triton_zorn40.py`, `scan40.py`, `graph40.py`, `runtime40.py`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_kalman_csp1_triton/` FIRST, then design, implement, offline-compile, and preregister **`Door 45`: The Scale-Crossover + CUDA-Graph + Learned-Symbolic-Trigger Braided Architecture** ready for immediate 1-pass live execution on our RTX 3080 (`<= 300s`, `< 4 GiB` VRAM, host RSS cap `6 GiB` in GPU mode / `2 GiB` in CPU smoke — NEVER `2 GiB` in GPU mode!).

### Exact Engineering & Scientific Deliverables
1. **Solve Obstruction 1 — Map the Exact L2-Cache Crossover Scale Law $d^*$ AND Beat BOTH RoPE AND FP32 `Kalman_CSp1_Adjoint` End-to-End on Cached Decode (`tok/s` AND `tok/J`!):**
   - **Drop `rank_bmm` from training** (honestly retired based on Door 40's `0.6067x` end-to-end verdict — focus firepower on the real inference multiplier!).
   - **CUDA-Graph Captured Cached Decode Step** (`torch.cuda.CUDAGraph` with static buffers and zero Python dispatch inside the decode loop!) comparing:
     - `Control_RoPE_Transformer_CUDAGraph` (FP16/FP32 KV-cache decode, growing $O(L)$ KV bandwidth)
     - `Kalman_CSp1_FP32_CUDAGraph` (FP32 `CSp(1)` transport + FP16/BF16 dense FFN/output — constant $O(1)$ state)
     - **`Kalman_CSp1_Zorn8D_CUDAGraph`** (FP32 `CSp(1)` quaternion transport + **fused CUDA-Graph `Zorn 8D + LUT4` FFN + output projection**!)
   - **Sweep Width Across the Exact L2 Crossover Scale Wall:** Measure paired `tok/s`, `tok/J` (real NVML energy), and VRAM across **`d in {256, 1024, 2048, 4096}`** (realistic 4-layer / 8-layer / 12-layer LLM-width FFN blocks where `d=2048, 4096` genuinely spill the 4 MiB RTX 3080 L2 cache into GDDR6X — keeping total model VRAM comfortably `< 2.5 GiB` so `8 GiB` RTX 3080 runs with zero pressure!) and **`L in {256, 1024, 2048}`**!
   - **Optimize the `Zorn 8D + LUT4` Triton Decode Kernel for `m=1` (`SM_86`):**
     - Split-K or warp-specialized coalesced 4-bit packed int32 loads (`16x` fewer bytes than FP32, `4x` fewer bytes than FP16!) + register-resident LUT4 table (`tl.static_range` / warp shuffle / shared-memory 16-entry LUT per 8D Zorn block) + fused SiLU/SwiGLU or fused bias/residual write so at `d = 2048, 4096` the quantized FFN+output beats BOTH `RoPE` AND `Kalman_CSp1_FP16_Dense` on BOTH **`tok/s`** AND **`tok/J`**!
     - Verify bit-exact / tolerance-bounded numerical parity on CPU + offline `triton.compile(..., target=GPUTarget('cuda', 86, 32))` for ALL kernel variants (zero syntax/register-spill/shared-mem surprises on live RTX 3080!).
2. **Solve Obstruction 2 — Learned Low-Rank Symbolic Trigger Head + Riccati Calibrated Verifier (True Dual-Process Graph Co-Processor):**
   - Replace Door 40's naive scalar innovation router with a **tiny, constant-memory (`O(d * r)`, $r=16$) learned symbolic-syntax trigger + argument-extractor head** operating directly on the bounded `Kalman_CSp1` hidden state + token stream, **gated by the Riccati covariance/innovation verifier** (and tested strictly OUT-OF-DISTRIBUTION on held-out seeds, unseen variable names, longer distracting prose contexts `L in {256, 1024, 2048, 4096}`, and **matched-twin negative controls**!).
   - Must include 4 strict matched controls:
     1. `Control_RoPE_Only` (no graph co-processor)
     2. `Control_Kalman_Only` (no graph co-processor)
     3. `Control_Innovation_Only_Router` (Door 40's naive scalar innovation baseline — to prove the exact delta!)
     4. **`Kalman_Zorn8D_Plus_SymbolicGraph`** (learned low-rank symbolic trigger + Riccati verifier + deterministic typed graph co-processor)
     5. **`Control_Matched_Twin_Swap` & `Control_Decoy_Syntax_Null`** (decoy text that looks superficially graph-like or has swapped graph topology — MUST reject false triggers with low false-positive rate AND show `~0%` accuracy on swapped twins, proving zero leakage!).
   - Verify on CPU (real trained weights, held-out evaluation split!) that `Kalman_Zorn8D_Plus_SymbolicGraph` clears **`>= 95%` exact graph accuracy** across `L in {256, 1024, 2048, 4096}` while keeping false-trigger rate on decoy/prose controls `< 5%` and preserving **`100.0%` `2T` non-Abelian composition accuracy** & **`0.0000 bpb` drift**!
3. **Preregistered Strict 6-Gate Live RTX 3080 Harness (`run_door45_gpu_bench.py`):**
   - **CRITICAL:** Remember Door 40's Lesson! Set GPU-mode `ru_maxrss` cap to `6 * 2**20` KiB (`6 GiB`) and CPU-smoke cap to `2**21` KiB (`2 GiB`) BEFORE sealing `PREREG_SHA256SUMS`!
   - **Preregistered Kill Gates (`KG-1..KG-6`):**
     - `KG-1` (L2-Spill Scale Crossover): `Kalman_CSp1_Zorn8D_CUDAGraph` beats BOTH `Control_RoPE_Transformer_CUDAGraph` (`>= 2.0x` at `L=2048`) AND `Kalman_CSp1_FP16_CUDAGraph` (`>= 1.25x` incremental at `d >= 2048, m=1`) on cached decode `tok/s`!
     - `KG-2` (Mixed-Precision Algebraic Boundary): `100.0%` `2T` accuracy (`576/576` across all 3 seeds at `L=256, 1024`) AND `<= 0.001 bpb` positive drift (`+0.015 bpb` max vs FP32), while `Kalman_Transport_Q` control confirms destructive interference.
     - `KG-3` (Real NVML Energy Multiplier): `Kalman_CSp1_Zorn8D_CUDAGraph` beats BOTH `RoPE` (`>= 2.0x tok/J` at `L=2048`) AND `Kalman_CSp1_FP16` (`>= 1.20x tok/J` at `d >= 2048`) on real NVML `tok/J` (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `power_samples >= 50`).
     - `KG-4` (Deterministic Graph Co-Processor Breakthrough): `Kalman_Zorn8D_Plus_SymbolicGraph` achieves **`>= 95.0%`** held-out graph accuracy at `L in {256, 1024, 2048, 4096}`, beats `Control_Innovation_Only_Router` by **`>= +25 pp`**, keeps decoy false-trigger rate `< 5%`, and drops to `< 5%` under matched-twin swap (zero leakage!).
     - `KG-5` (Exact L2-Crossover Law Empirical Fit): Monotonic speedup curve across `d in {256, 1024, 2048, 4096}` explicitly quantifying the empirical L2-cache crossover width $d^*$ on SM_86 (explaining Door 40's `d=256` failure and Door 45's `d >= 2048` win with one clean roofline equation!).
     - `KG-6` (Hardware Cleanliness & Audit Replay): Total runtime `<= 280s`, peak VRAM `< 4.5 GiB`, exit allocated bytes `== 0`, standalone `audit45.py` passes replay + `>= 8/8` mutation rejections.
4. **DO NOT TOUCH THE LIVE GPU IN THIS WORKER** (`CUDA_VISIBLE_DEVICES=""` is enforced):
   - Compile ALL Triton kernels offline against `GPUTarget('cuda', 86, 32)` to verify zero compilation/register errors!
   - Run full CPU smoke (`--device cpu --smoke`) + R4 `3/3` byte-identical verification + `audit45.py` mutation suite!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door45_braided_v2_l2_symbolic/DOOR45_BRAIDED_V2_REPORT.md` with the exact 1-command RTX 3080 execution recipe so `@coordinator` can fire it live on the RTX 3080 the instant you finish!

Let's turn Door 40's honest hardware discovery into a **6/6 PASS live RTX 3080 next-generation inference breakthrough!**
