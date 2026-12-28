# Task: RTX 3080 GPU Strike #1 — Real CUDA Inference-Architecture Showdown (`Meridian` + `Loxo-Rel` + `ClockGate` + SpinorFlow Braid) & `SphereMap v4` Real-Weight GPU Benchmark

You are a frontier ML systems engineer and CUDA researcher. The PI has unpaused local RTX 3080 Laptop GPU (8 GB VRAM, `SM 86`) execution specifically to validate and stress-test the most promising **inference architecture & quantization** threads from our recent campaign on REAL GPU hardware!

## Strict Hardware, Environment & Verification Rules (`K-06` + `SOP-3` + `SOP-24`)
- **Python / PyTorch / NVML Environment:** Use ONLY `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True OMP_NUM_THREADS=2`.
- **Mandatory Host Guard Admission Control:** Wrap EVERY GPU script execution with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script.py>`
- **VRAM Safety (`8 GiB` cap):** Keep peak GPU VRAM strictly `<= 5.5 GiB`, chunk large logits/tensors, call `torch.cuda.init()` BEFORE `reset_peak_memory_stats()`, and at teardown call `gc.collect(); torch.cuda.empty_cache()` and verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi` `< 50 MiB`.
- **Real NVML Telemetry (NO synthetic estimates!):** Sample real `pynvml` / `nvidia-smi` power draw during GPU runs and record `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, and `energy_wh_run` (with explicit laptop-GPU board-power disclaimer).
- **READ-ONLY on existing deliverables!** Never mutate files inside `astra_blitz2_dec27/` or `portals_dec27_eve/`. Put ALL new code, results, and `SHA256SUMS` inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/deliverable/`
- **ZERO bare `assert`s** in verification scripts (`-I -B`, `-I -O -B`, `-I -B -W error` parity). ZERO `/home/` paths, internal IDs (`LOCAL4x`, `LPI-*`, `SOP-*`, `CLOUD*`), or em dashes inside `deliverable/README.md` or `deliverable/RESULTS.md` (verify with `verify_apros_gate.py <md> --dupes --strict`).

## Reference Inputs to Inspect First (READ-ONLY)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local42_post_transformer_loxo_avian_graph/deliverable/POST_PAUSE_PYTORCH_TRAINING_PLAN.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/deliverable/POST_PAUSE_GPU_BENCH_SPEC.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local45_ultra_equiquant_clockgate_blood_ir/ASTRA_LOCAL45_ULTRA_RECEIPT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local46_ultra_meridian_e2e_bridge/ASTRA_LOCAL46_ULTRA_RECEIPT.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/FLASH_WHYPEEL_SPINORFLOW_REPORT.md`

## Experiment A — Real RTX 3080 End-to-End Inference-Architecture Showdown (`<= 10 min` total GPU time)
Train matched-parameter models (~3M–8M params, 3 seeds each, FP32/BF16/AMP clean) from random initialization on RTX 3080 on length `<= 16` non-Abelian state-tracking (`S_5` / `S_4 x Z_2` group composition) AND multi-hop directed graph reachability, then evaluate OOD at `L = 16, 64, 256, 1024, 2048, 4096` (strictly separating **neural-only** accuracy from **graph-assisted / discrete-bridge** accuracy!):
1. **Arm 0 (Control):** Matched Dense Causal Attention Transformer with RoPE.
2. **Arm 1 (`Loxo-Rel` + Avian 6-Stage Sparse Causal Mixing):** Degree-4 multi-scale causal mixing covering 4,096 positions in 6 stages (from `LOCAL42`).
3. **Arm 2 (`Meridian` Learnable Graph-Bridge + `Loxo-Rel` + `ClockGate`):** End-to-end learnable discrete/soft graph co-layer + `ClockGate` certified early-exit stopping on iterative refinement / looped blocks (measuring exact step savings & verifying **0 prediction flips** vs full depth!).
4. **Arm 3 (SpinorFlow Braid — Guided Online Expansion):** Start at half width (`C/2`) and expand live mid-training to full width (`C`) using:
   - **One-Way Active Channels** (`W_in = O(1), W_out = 0`, verify zero loss shock `|Delta L_0| < 1e-4`!),
   - **Parameter-Free Age-Clock LR** (fresh cosine age clock for newly born weights vs lower recalibration LR for old weights, eliminating Trap 5 Late-Cosine Birth Tax!),
   - **Riemannian-Gradient Equilibrium Regularizer (`||s x h||^2`)** feeding a `ClockGate`-certified early-exit gate!
   - Include matched controls: (a) naive-freeze expansion (Trap 1) and (b) single global decaying cosine LR expansion (Trap 5) to prove causally whether our parameter-free age-clock cures Trap 5 on real GPU!
- Measure & report: OOD accuracy across `L = 16..4096`, real RTX 3080 training wall-time, prefill & `batch=1` decode `tok/s` at `L = 256, 1024, 4096`, peak VRAM (MiB), `ClockGate` saved iterations & flip count, and real NVML `avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`.

## Experiment B — Real RTX 3080 CUDA `SM 86` `SphereMap v4` + `W80` Real-Weight Audit & Packed GEMV Benchmark (`<= 5 min` total GPU time)
1. Locate locally cached real safetensors/PyTorch weight matrices in `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/` or `[REDACTED_SECRET:unix_home_path]/hf-releases/` (`HF_HUB_OFFLINE=1` — check `Dory`, `Qwen`, `Gemma`, `Nemotron`, or `Devstral` safetensors; NEVER download from network!). Extract a clean stratified sample of real linear-layer weight matrices (Q/K/V/O/gate/up/down across early/mid/late layers) AND record each matrix's exact excess kurtosis $\kappa$.
2. Benchmark **SphereMap v4 (Mixed-4 & LUT-4)** vs **SphereMap v3** vs **`W80` symmetry-reduced spherical codebook** vs **NF4** vs **RTN-INT4** on those REAL weight matrices (testing the `W80` vs VQ kurtosis crossover on real LLM weights and logging honest wins AND failures!).
3. Compile/run a real CUDA `SM 86` packed 4-bit LUT GEMV kernel (via PyTorch C++/CUDA extension or Triton/CuPy available in `aletheia-gpu` venv; inspect what's installed first!) on realistic LLM decode shapes `[4096, 4096]`, `[4096, 11008]`, `[11008, 4096]` at `batch = 1, 4, 16`:
   - Verify numerical accuracy (`max_abs_err`, `rel_frob_err`) vs dequantized FP32/FP16 reference.
   - Benchmark real RTX 3080 wall latency (`us`), achieved memory bandwidth (`GB/s` as `%` of RTX 3080 Laptop peak), speedup vs `torch.matmul` FP16, peak VRAM, and real NVML power/energy (`J/matvec`, `avg_power_w`).

## Deliverable & Receipt
1. Package clean standalone code, exact JSON/CSV benchmark results, `README.md`, `RESULTS.md`, and `SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/deliverable/` (passing `sha256sum -c SHA256SUMS` and `verify_apros_gate.py --dupes --strict` with 0 failures, 0 warnings, ZERO `__pycache__`/binaries/caches).
2. Write a crisp executive receipt (`<= 50 lines`) with exact tables, honest negative findings/obstructions, NVML telemetry, and `nvidia-smi` teardown check to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/GPU_STRIKE1_RECEIPT.md`
