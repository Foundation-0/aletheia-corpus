# Astra Frontier GPU & Architecture Strike — `WissiW/aurel` 3-Term Ozaki FP16 Tensor-Core + Wave-PDE Transfer on SM 86 (`LPI-414`)

You are executing a frontier real-silicon CUDA + bare-operator transfer strike on our local NVIDIA RTX 3080 Laptop GPU (`sm_86`, 8 GiB VRAM) inspired by the MIT-licensed repository `WissiW/aurel`.

## Core Mission & Deliverables
Work exclusively under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/`

Write your final concise executive report (`<= 40` lines at top with exact tables, SHAs, NVML telemetry, and kill-gate verdicts) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/ASTRA_AUREL_OZAKI_REPORT.md`
And stage a clean, audit-ready PR deliverable (if transfer beats kill gates!) in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/deliverable/` (with `SHA256SUMS`, zero leaks, zero `__pycache__`, `apros --dupes --strict` `0/0`).

## Mandatory Host & GPU Hygiene (`SOP-20` / `K-06` / `SOP-13`)
- Wrap EVERY GPU compile+benchmark command via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 600 -- <cmd>`
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (system Python lacks `numpy`/`torch`; set `HF_HUB_OFFLINE=1` if loading local caches).
- Keep peak VRAM strictly `< 5 GiB`, verify `torch.cuda.memory_allocated() == 0` and GPU idle `< 50 MiB` after each run, and log real NVML power/energy (`nvml_avg_power_w`, `energy_j`, `tok/J` or `GFLOP/J` with measurement disclaimer).
- Keep any shallow clone (`git clone --depth 1 https://github.com/WissiW/aurel.git`) inside `aurel_ozaki_sm86/upstream_aurel/` (NOT `/tmp`, which has a tight quota!) and NEVER include upstream weights or binaries inside `deliverable/`.
- Strictly respect `WissiW/aurel`'s MIT license (preserve attribution if referencing any algorithm; write clean-room SM 86 CUDA/C++/Python kernels in `deliverable/`).

## Phase 1 — Primary `T^0` Code & Math Excavation of `WissiW/aurel`
1. Shallow-clone `WissiW/aurel` into `aurel_ozaki_sm86/upstream_aurel/`.
2. Inspect the exact CUDA implementation of:
   - The **3-term Ozaki FP16 Tensor-Core splitting kernel** (exact exponent/mantissa splitting formula, block/warp `mma`/`wmma` tile schedule, accumulation order, precision floor, register/shared-memory occupancy, why `4 blocks/SM` won on `sm_120`).
   - The **19.00 KiB INT8 rank-12 damped wave-PDE operator** (`K=4` untied steps, `D_4`-tied 8-ray Green propagation, quantization scales, damping factors, why zero MLPs/LayerNorm succeeded where pattern tables took 36.5 MB).
   - Run `scripts/verify_match.py` (CPU only, ~2s) to independently verify `aurel`'s sealed match claim (`51.20%` over 2,000 games).
3. Also scan `aurel`'s CUDA/Rust code for any genuine bug, precision hazard, or `sm_86` portability fix worth noting as an optional MIT upstream contribution (do NOT open any PR — report only!).

## Phase 2 — Real-Silicon SM 86 Experiment A: 2-Term & 3-Term Ozaki FP16 Tensor-Core Kernels + `SphereMap v4-Turbo` LUT4 Tail Hybrid
Inspect our recently shipped `Moissanite-Labs/kernels#78` (`SphereMap v4-Turbo` LUT4 on SM 86) or local `scratch/sprint_dec24/play1*` / `gpu_strike3_fast_lut4_v2_and_real_llm/` receipts to get exact benchmark shapes & baselines (`Dory-2.0-4B` / `Qwen2.5-1.5B` projection matrices `N × K`, e.g., `2560×2560`, `2560×9728`, `1536×8960`, batch sizes `M ∈ {1, 8, 16, 64, 256}`).
1. Implement clean, standalone SM 86 CUDA kernels (`nvcc -arch=sm_86 -O3`) for:
   - **Ozaki-2 (2-term FP16 Tensor-Core split)** and **Ozaki-3 (3-term FP16 Tensor-Core split)** using `wmma` / `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32` (FP32 accumulation!), measuring exact relative error vs FP64 reference, max ULPs, throughput (TFLOP/s & latency us), occupancy, and NVML `GFLOP/J` vs FP32 cuBLAS (`SGEMM`) and TF32 cuBLAS (`CUBLAS_COMPUTE_32F_FAST_TF32`) and FP16 cuBLAS (`HGEMM`).
   - **CRITICAL TRANSFER TEST (Ozaki Residual / Bit-Plane Hybrid for LUT-4 Quantization):** Test whether a **2-plane / Ozaki-style residual split on our `SphereMap LUT-4` quantization** (quantizing primary weights to 4-bit spherical LUT + ultra-sparse/low-rank FP16 Ozaki tail residual for high-kurtosis/heavy-tail rows or blocks, OR 2-term INT4/FP16 Tensor-Core accumulation) closes the `LUT-4` vs `NF4` raw-PPL tail gap (`8.721 -> <= 8.64`) at `< 8%` bandwidth/latency overhead!
   - Test on REAL weights/activations if local HF cache (`Qwen2.5-1.5B` or `Dory-2.0-4B` under `$HOME/.cache/huggingface/` or `$HOME/hf-releases/`) is available offline (`HF_HUB_OFFLINE=1`), AND on matched heavy-tail synthetic + isotropic null matrices (`Law 3` matched null!).
2. **Pre-Registered Kill Gates (Experiment A):**
   - `K-A1 (Precision)`: Ozaki-3 FP16 Tensor-Core achieves relative L2 error `< 1e-6` vs FP64 on ill-conditioned/heavy-tail matrices (beating TF32's `~5e-4` by `> 100x`).
   - `K-A2 (SM 86 Speed & Energy)`: Ozaki-2 / Ozaki-3 beats FP32 cuBLAS (`SGEMM`) in real SM 86 wall-clock latency AND NVML `GFLOP/J` at `M >= 64` (report honestly if Ozaki-3 loses to SGEMM at `M = 1` memory-bound decode — zero cherry-picking!).
   - `K-A3 (Quantization Tail Transfer)`: Report honestly whether Ozaki-style residual/split beats uniform LUT-4 on heavy-tail error / real-LLM PPL & KL vs matched byte-budget baseline (`NF4` / `LUT-4 + FP16 outlier channels`) or fails the kill gate!

## Phase 3 — Bare-Operator Experiment B: 19 KiB INT8 Low-Rank Wave-PDE vs Graph-Depth / `HoloSphere`
1. Strip `aurel`'s `K=4` damped wave-PDE (`r=12` INT8, `D_4` 8-ray Green) to its bare mathematical operator (`Stage A -> B`):
   $$\mathbf{u}_{t+1} = \alpha_t \mathbf{u}_t + \beta_t \mathbf{v}_t, \quad \mathbf{v}_{t+1} = \gamma_t \mathbf{v}_t + G_{\text{ray}}(U_t V_t^\top \mathbf{u}_t)$$
2. Compare directly against our `weft-loom#87` Graph-Depth deterministic operator and `HoloSphere`/`SpinorFlow` damped `BAOAB` symplectic propagator (`Law 5`: isolate exact structural match vs genuine differences, e.g., `O(N)` Green-kernel spatial mixing + low-rank INT8 channel mixing vs dense `O(N^2)` attention!).
3. Run a fast, falsifiable controlled ablation (same parameter budget `~20 KiB` INT8!) on a non-trivial structured spatial/graph reasoning task (e.g., 2D cellular/shortest-path/parity-wave propagation or 8×8 board reachability/graph-depth benchmark) comparing:
   - Arm 1: `aurel`-style `K=4` untied damped low-rank INT8 wave-PDE (`r=12`),
   - Arm 2: Matched-byte dense INT8 MLP baseline,
   - Arm 3: Matched-byte `K=4` undamped (zero-damping) ablation + random-permutation matched null (`Law 3`).
4. Apply **SOP-27 Recursive "Why?" Peeling (T1-T4 sieve)** to every surprise/mismatch observed in Experiments A and B!

## Phase 4 — Clean Packaging & Self-Checks
- Package any verified SM 86 Ozaki CUDA kernel + benchmarks + wave-PDE transfer results + `README.md` + `RESULTS.md` + `SHA256SUMS` inside `deliverable/`.
- Run 3-mode Python R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, 0 bare `assert`s), verify `apros --dupes --strict` `0/0` (using `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py` or `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py`), and confirm `0` leaks/internal IDs/host paths inside `deliverable/`.
- Write `ASTRA_AUREL_OZAKI_REPORT.md` (with `<= 35` line Executive Summary at top!).
