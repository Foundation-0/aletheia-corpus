# ASTRA-71-GPU — Live RTX 3080 Benchmark of Online DAWG Multi-Branch Tree Speculative Decoding + Batched `tree_lut4_gemm.cu` on `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`

## Working Directory & Preregistration
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra71_dawg_tree_lut4`
- Phase 1 Prep Report: `ASTRA71_DAWG_TREE_PREP_REPORT.md` (SHA-256 `91b0a05de028`)
- Locked GPU Preregistration: `PREREGISTRATION_GPU71.json`

## Hard Constraints
1. **Strict Host Guard (`K-06`):** Run GPU execution wrapped in `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3000` with `CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`. Verify `nvidia-smi` shows `< 300 MiB` before start and `< 50 MiB` + `torch.cuda.memory_allocated() == 0` after teardown (`GPU_TEARDOWN_71.json`).
2. **ZERO Weight Modification & 100% Bit-Exact Greedy Parity:** Read `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv` strictly read-only. Every single arm (`Base_Autoregressive`, `Linear_PLD4`, `Linear_PLD8`, `DAWG_8`, `DAWG_12`, `DAWG_16`) MUST produce **100% bit-exact (`0.0` token diff)** greedy output against `Base_Autoregressive` across ALL 24 real workloads (`code`, `RAG`, `structured/math`, `cold_prose`). Any non-zero token diff is an immediate `FAIL` — diagnose and fix any CUDA/masking/KV-cache rollback bug cleanly before declaring PASS!
3. **Full Live GPU Execution & Profiling:**
   - First run `src/run_gpu_bench71.py --gpu` (verifying every preregistered arm, `tree_lut4_gemm.cu` vs PyTorch/v4-Turbo numerical parity, per-task wall-clock `tok/s`, acceptance lengths, cold-prose latency delta, peak VRAM, and raw 5 ms NVML board-only power/energy `J/tok`, `tok/J`, `Wh`).
   - **Kernel Microbenchmark & Optimization Loop (SOP-25 Expectation-Mismatch Inversion):** If `tree_lut4_gemm.cu` at `K=8/12/16` does NOT achieve real wall-clock speedup over `Linear_PLD8` and `Base_Autoregressive` on `RTX 3080 (sm_86)`, profile exact per-phase time breakdown (`tree_lut4_gemm` vs attention mask vs KV-cache update vs Python/host overhead vs CUDA Graph capture!) and diagnose/optimize the real bottleneck (e.g., CUDA graph capture for fixed tree widths `K=8, 12, 16`, warp-level shared-memory reuse across the `K` tree tokens in `tree_lut4_gemm.cu`, zero host-device syncs inside the decode loop) while preserving `0.0` bit-exact token parity and recording BOTH the initial baseline measurement AND any post-optimization measurement honestly!
4. **Independent Verification, Mutations & `3x R4`:**
   - Run an independent GPU-output verifier checking all 24×arm token sequences for exact equality, recomputing `tok/s`, `J/tok`, `tok/J` from raw per-step & NVML logs (zero summary-of-summary), verifying `SHA256SUMS_GPU71.txt`, running `mutate_gpu71.py` (100% kill), and confirming `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) on all verification scripts.
5. **Deliverable Report:**
   - Write `ASTRA71_DAWG_TREE_GPU_REPORT.md` with:
     - Executive verdict (`BREAKTHROUGH_SPEEDUP`, `PARTIAL_DOMAIN_WIN`, or `FALSIFIED_WALLCLOCK`)
     - Full headline table across all 4 workload families (`code`, `RAG`, `structured/math`, `cold_prose`) + pooled overall: `Base`, `Linear_PLD4`, `Linear_PLD8`, `DAWG_8`, `DAWG_12`, `DAWG_16` (`tok/s`, speedup vs Base & vs `PLD-8`, mean accepted tokens/step, exact token diffs `0/N`, peak VRAM MiB, NVML avg W board-only, `J/tok`, `tok/J`)
     - Cold-prose regression check (`<= 1%` wall-clock target)
     - Kernel latency breakdown & any SOP-25 optimization delta (before vs after)
     - GPU teardown confirmation (`GPU_TEARDOWN_71.json`) + `SHA256SUMS_GPU71.txt` + mutation & `3x R4` receipts.
