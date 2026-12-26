# Brief: LPI-325c — GPU V3 Repaired Kernel + Schmitt SEIG-5 + Real Trained LLM Quality & Speed Proof

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/SOP27_WHY_PEEL_GPU_ASYNC_MCP_V2.md` and `PREREG_LPI325C_REAL_LLM_GPU_V3.md` first, plus inspect the existing V2 code in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/`.

## Strict Constraints
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/Triton/Transformers/Datasets (`HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Wrap EVERY live GPU run in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- ...` (single 1-Pass GPU budget; verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on exit; halt on any NVML fault bit).
- ZERO bare `assert`s anywhere in code or tests (use explicit `if not ...: raise RuntimeError(...)`).
- NEVER modify thresholds or cherry-pick layers to force a PASS. Report honest `PASS` / `PARTIAL` / `FAIL` against every locked gate `KG-325c-1..4` plus the exact sparsity-vs-perplexity frontier!

## Part A: Repaired V2.1/V3 Triton Kernel + Schmitt SEIG-5 + Simpson-Free Paired A/B (`4096^2`, `L=32`, `B in {1, 8, 32}`)
Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/gpu_hardware_mcp_v3.py` fixing ALL 4 findings from `SOP27_WHY_PEEL_GPU_ASYNC_MCP_V2.md`:
1. **Native single FP16 MMA** (remove V2's `2x` FP32-split MMA overhead while keeping relative L2 vs FP32 `< 0.001`).
2. **Full `sm_86` SM occupancy at `B=32`** (`bn=64` or split-K giving `>= 48` CTAs instead of `32/48` SM underfill).
3. **Tiled shared-`X` `_project_u`** (eliminate V2's `12.8x` / `268.4 MB` read amplification).
4. **Schmitt hysteresis (`0.98` enter / `0.92` exit)** on `SEIG-5` async 20 Hz telemetry daemon (`<= 2` transitions per stress cycle, zero `P_crit = 74.40 W` chatter) + **2 s GPU pre-warm** + **step-interleaved paired A/B replays** inside the same 50 ms clock epoch so neither regime-mix Simpson's paradox nor `0x4` DVFS edge transients confound timing.
- Measure `Dense cuBLAS` FP16, `Full 64/64 Triton`, `Fixed (14,8)`, `Adaptive MCP`, and `Shuffled Null` at `B in {1, 8, 32}` (plus NVML avg power, J/step, EDP, hot-path telemetry read tax, transition count, and 160/160 live GPU Paired-RoPE Hermitian XOR invariance check).

## Part B: Real Trained Offline LLM Perplexity + KL + Sparsity Pareto Frontier (`KG-325c-1` & `KG-325c-3`)
- Use local offline cached `Qwen/Qwen2.5-1.5B` (or `Qwen/Qwen2.5-3B` if comfortably under VRAM & wall budget — `Qwen2.5-1.5B` has `D=1536`, `intermediate=8960`, 28 layers, loads in `< 3.5 GiB` FP16 and calibrates fast!) and local offline cached `Salesforce/wikitext` (`wikitext-2-raw-v1`, strictly disjoint `train` calibration vs `test` evaluation sequences).
- Calibrate linear projections (attention Q/K/V/O and/or MLP gate/up/down — clearly document exact scope & parameter coverage!) into:
  - Packed 2-bit ternary bulk `Q_ell in {-1, 0, +1}` partitioned into `K=64` Hessian/activation-magnitude-grouped input strips `I_t`
  - Calibrated SVD residual `(U_ell, V_ell)` (`R in {4, 8, 16}`) of `W_ell - gamma_ell * Q_ell`
  - Input-dependent active strip router `s_t(x) = ||x_{[:, I_t]}||_2 * g_{ell,t}` (where `g_{ell,t}` is calibrated from `train` only).
- Evaluate on held-out `wikitext-2` test split:
  1. `Dense FP16` reference PPL
  2. `Full 64/64` 2-bit ternary + rank-8 residual PPL & KL-to-Dense
  3. `Active MCP (14/64, R=8)` vs **`100` random-mask `Shuffled Null (14/64, R=8)` draws** (exact permutation `p`-value, Holm-corrected, relative PPL reduction, KL reduction)
  4. `Active MCP Cool (10/64, R=4)` vs `Shuffled Null Cool (10/64, R=4)` (`KG-325c-3`)
  5. **Sparsity-vs-Perplexity Pareto sweep** at `K_act in {10, 14, 24, 32, 48, 64}` (with `R=8`, and `R=16` at `K=14`) + matched `Shuffled Null` at each `K_act`, so even if pretrained dense weights cannot hold `+5%` PPL at `K=14/64` (`21.9%`), we pin down the EXACT `K*` crossover where ternary strip-gating meets `< +5%` PPL AND `>= 3x` GPU speedup!
  6. Also time the repaired V3 kernel on the real model's exact linear shapes (`D=1536` / `8960` or `2048` / `11008`) on the RTX 3080!

## Part C: Isolated 3-Mode CPU Replay & Planted Faults (`KG-325c-4`)
- Implement `--cpu-replay` mode (runs under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` using saved `replay_v3.json`) with `>= 12` planted faults (Schmitt chatter, shuffled-null swap, calibration/test split leakage, rotation invariance, NVML fault-bit guard, kernel numerical error, etc.).
- Verify byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error` (`0` warnings, `0` bare asserts).

## Deliverables
1. Code + `replay_v3.json` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/`
2. Detailed honest report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V3_REAL_LLM_REPORT.md` (`PASS` / `PARTIAL` / `FAIL` on each of `KG-325c-1..4`, exact numbers, Pareto table, NVML telemetry, 3-mode CPU R4 SHA-256).
3. Compact receipt (`<= 35` lines) `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI325C_GPU_V3.md`.
