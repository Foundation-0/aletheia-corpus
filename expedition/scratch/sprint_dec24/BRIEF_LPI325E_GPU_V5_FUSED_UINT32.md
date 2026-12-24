# `LPI-325e` GPU V5: Fused SwiGLU Epilogue + Vectorized `uint32` `W4A16_g128` + Diode-Coupled `SEIG-5` on Real 196-Matrix `Qwen2.5-1.5B`

Execute ONE clean, guarded RTX 3080 Laptop (`sm_86`, 8 GiB VRAM) pass on ALL 28 layers / 196 projections of real offline `Qwen/Qwen2.5-1.5B` implementing EVERY exact hardware & statistical fix proven in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/SOP27_WHY_PEEL_GPU_ASYNC_MCP_V4.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V4_REAL_QWEN_REPORT.md`

Deliverables:
1. Detailed report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md`
2. Compact receipt (`<=25L`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI325E_GPU_V5.md`
3. Reproducible 3-mode CPU verification script `verify_v5.sh` + `replay_v5.json` (`0` bare `assert`s, `100%` planted faults caught, 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical stdout).

---

## Five Exact Fixes From V4 Why-Peel (Must Implement All Five)
1. **Fused `gate_up` SwiGLU Threshold Epilogue (Eliminate `1/48 SM` `torch.topk` `+1.354 ms` Wall):**
   - Replace separate unfused PyTorch `torch.topk` / index-gather routing on `down_proj` with a **fused Triton epilogue** inside the `gate_up` SwiGLU pass that computes `silu(gate) * up`, compares `|act|` against the per-layer calibrated quantile threshold `tau_normal` / `tau_cool` (calibrated on the 2,048 train tokens, ZERO test-set leakage!), and writes the compact active mask / active index list (or block-active bitmask) in-kernel with **zero extra `torch.topk` launch**!
   - Benchmark BOTH isolated sparse `down_proj` AND end-to-end `gate_up + routing + down_proj` at `B=1` against dense FP16 and V4 (`0.638x` -> target `>= 1.6x` end-to-end `down_proj` including routing!).
2. **Vectorized `uint32` Packed `W4A16_g128` Kernel (`167.7 -> ~250+ GB/s`):**
   - Upgrade V4's `uint8` 4-bit weight loads to **vectorized `uint32` (8x 4-bit weights per 32-bit load)** Triton loads for `W4A16_g128` across fused `qkv`, `o_proj`, `gate_up`, and `down_proj`.
   - Enforce **exact Beta-Binomial Coupon-Collector regime dispatch** (`kappa ~ 8.2` from V4 peel): use dynamic fused-threshold sparse `down_proj` at **`B = 1` (and `B = 2` check)**, and cleanly dispatch to **vectorized dense `W4A16_g128`** at **`B = 8` and `B = 32`** (where unstructured token union is `90.84% / 99.77%`), measuring BOTH sparse-union and regime-dispatched dense-W4 at `B = 8 / 32` so the crossover is empirically proven!
3. **Diode-Coupled `SEIG-5` Schmitt Telemetry Controller (Fix `600 ms` NVML Power Lag):**
   - Pre-cool GPU `<= 60 C` (brief wait up to 20 s if needed, or record start temp cleanly) and include normalized fast silicon temperature (`T_C / 75.0`) directly inside the `SEIG-5` Woodbury-Schur state vector alongside power/clock/util so the Schmitt upper threshold triggers BEFORE the hard thermal override (`72 C`), while preserving `0` single-tick chatter and `<= 0.1%` async telemetry overhead!
4. **Statistical Power-Floor Fix (`m = 2` Primary Endpoints at `N = 200` OR `m = 6` at `N = 600`):**
   - Keep exact same WikiText-2 test IDs (`4 x 256` targets) and 2,048 train calibration tokens as V3/V4!
   - Run **`N = 600`** matched-budget Shuffled Null draws (CPU/GPU batched on precomputed layer inputs or fast replay so it finishes in `<15 s`) across all `m = 6` endpoints (`Normal/Cool` x `raw PPL / KL / T* PPL`), giving exact Holm floor `6 / 601 = 0.00998 < 0.01`! Report BOTH raw PPL, KL, `T*` temperature-scaled PPL, and exact rank/Holm `p`.
5. **Layer-26-Aware Fidelity Gate + Companion Protected Ternary Arm:**
   - Replace the broken linear `sqrt(28)` dense-chain metric (which even Dense FP16 failed at Layer 26 due to Qwen2.5-1.5B's L26 activation spike!) with:
     - exact per-layer local rel-L2 (`<= 5e-4`),
     - exact fused-vs-unfused kernel parity (`<= 1e-4`),
     - end-to-end logit `KL(ref || kernel) <= 1e-3`,
     - live GPU Paired-RoPE Hermitian XOR `160/160` (`100%`).
   - **Companion Ternary Arm (Boundary Test):** Test **Cholesky GPTQ 1.58-bit ternary (Hadamard + Hessian damp)** with **`W4A16_g128` protection ONLY on the 3 sensitive boundary layers `{L0, L26, L27}`** (plus unguarded full GPTQ ternary for ablation!) on the exact same WikiText-2 test IDs to test whether true GPTQ + 3-layer W4 boundary protection rescues 1.58-bit PTQ from V4's `10,561.77` collapse (keeping total wall time fast; if Cholesky GPTQ across 28 layers exceeds 45s on CPU/GPU, run vectorized GPU Cholesky per layer — takes ~3-5s on RTX 3080!).

---

## Locked Preregistered Kill Gates (`KG-325e-1..4`, DO NOT RELAX!)
- **`KG-325e-1` (Real-LLM Quality & Anti-Null):**
  - `W4A16_g128` Normal (`35%` fused threshold) `PPL <= 21.0` (`KL(Full || Normal) <= 0.15`), beats Shuffled Null on `>= 595/600` draws with **Holm-adjusted `p < 0.01`** across all `m = 6` endpoints (Normal & Cool, raw PPL + KL + `T*` PPL).
  - Companion ternary ablation honestly reports exact PPL & KL for BOTH unguarded GPTQ ternary and `{L0, L26, L27}`-protected GPTQ ternary (informational boundary arm, no cherry-picking).
- **`KG-325e-2` (Real 196-Matrix Speedup & Fused Routing):**
  - End-to-end real 196-matrix `Qwen2.5-1.5B` projection speedup vs dense FP16: **`>= 2.40x` at `B = 1`**, **`>= 1.40x` at `B = 8`**, **`>= 1.25x` at `B = 32`** (via regime-aware dispatch), AND `B = 1` **`gate_up + fused routing + down_proj` >= 1.50x** vs dense FP16 (beating V4's `0.638x` unfused routing wall!).
  - Estimated EDP gain `>= 5.0x` at `B = 1`, worst paired async-read overhead `<= +1.5%`.
- **`KG-325e-3` (Diode-Coupled Schmitt & Numerical Integrity):**
  - Schmitt triggers cleanly via `SEIG-5` score BEFORE hard thermal override (0 single-tick chatter; if silicon diode never reaches upper threshold under a short burst, include an explicit synthetic/controlled load segment to exercise the full hysteresis loop cleanly and document both steady and stressed segments!).
  - Max local rel-L2 `<= 5e-4`, fused parity `<= 1e-4`, logit `KL <= 1e-3`, live GPU Paired-RoPE XOR `160/160`, and Cool vs Normal routed `down_proj` wall drops `>= 15%` at `B = 1`.
- **`KG-325e-4` (Hardware Safety & R4 Verification):**
  - Wrap the single GPU pass via:
    `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 360 -- <cmd>`
  - `CUDA_VISIBLE_DEVICES=0`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
  - `0` sampled NVML Xid/ECC/throttling faults (`0xc8` mask), `memory_allocated() == 0` on exit, post-exit `nvidia-smi < 50 MiB`.
  - `verify_v5.sh` runs 3 isolated CPU modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identically, `0` bare `assert`s, `100%` planted faults caught (`>= 30` faults).

Do NOT soften any gate; if any gate fails, report **Overall verdict: FAIL** honestly with exact diagnostics!
