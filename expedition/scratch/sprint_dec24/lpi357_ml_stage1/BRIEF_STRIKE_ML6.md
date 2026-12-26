# Brief: Strike ML-6 — Loop-Compatible Layer-Local Output-Side Factored Gauge (gpt-6.3-astra)

STRICT CONSTRAINTS:
- Strict H4 compliance: ZERO Claude references. CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), `$0` cloud spend.
- ZERO hardcoded `/home/<user>` paths in Python/C++/FINDINGS (use `sys.executable`, `Path.home()`, relative paths).
- ZERO bare `assert`s anywhere in scripts.

READ FIRST:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml6_factored_gauge/PROTOCOL.md` (preregistered kill gates `KG-ML6A` & `KG-ML6B` — do NOT loosen any threshold!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/ML5B_WHY_PEEL_AND_ML6_DESIGN.md` (exact theory + FLOP/RAM budget).
3. Reuse/inspect model-loading helpers & shard paths from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml5b_dory_full_arch/run_strike_ml5b.py` and `kernels.cpp` so you don't reinvent safetensors/Dory/Inkling/Gemma-4 weight loading!

MISSION:
Implement, compile, benchmark, and R4-verify Strike `ML-6` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml6_factored_gauge/`:
1. **Fast C++17/OpenMP Kernel (`kernels_ml6.cpp`) + Runner (`run_strike_ml6.py`):**
   - Implement fast `F_KH` (`H_1024 \otimes O_3` for Dory `3072`, `H_256 \otimes O_9` for Inkling `2304`, `H_512 \otimes O_3` for Gemma `1536`), fast `b=64` block-diagonal `QC-5` fitter (`48` independent `64x64` blocks -> O(10ms) per matrix in OpenMP!), fast 2-stage Monarch `B_{l,2} P B_{l,1} F_KH` fitter (with an exact strided cross-block permutation `P` that distributes each 64-block across different output blocks!), and `Random-B_l` matched null.
   - Also compute the per-layer Dense `KH+QC-5` reference on Dory `L0.out, L1.down, L2.out, L3.down, L4.out, L5.o_proj, L14` output (on seed 101 + all 5 seeds if fast, or exact `64x64`/dense comparison on all 5 seeds — keep total script runtime `<90s` so 3x R4 finishes in `<5 min` total!).
   - IMPORTANT CHECK: Test BOTH **1-stage `B_l F_KH` (`b=64`, and optionally `b=128` if useful as ablation)** AND **2-stage Monarch `B_{l,2} P B_{l,1} F_KH` (`b=64`)**!
   - Also check whether applying `ML-6` on **INPUT projections too** (`W_in R_in^T` with online `F_KH` on input activation `x` — i.e. standard QuaRot online Hadamard on input vs output-only `ML-6`) helps sequential token/t4 L2! Keep the primary `KG-ML6A/B` evaluation strictly on the preregistered output-side `R_l = B_l F_KH` (+ `$0` GQA `V`) and Monarch 2-stage so there is zero goal-post moving; log any input-side ablation separately if insightful!
2. **Exact Verification of ALL 3 Real Cached Models (NO SYNTHETIC SUBSTITUTES!):**
   - **Dory 2.0 4B:** Unquantized FP64 & BF16 exactness on `L0–L5` + conditioned `L14` (explicitly verifying ZERO diagonal-gate error across `D`!). Sequential `L0–L5` W3/W4 RTN-64 propagation (5 seeds `101..505`, real token windows + `t_4` probes) + conditioned `L14` output quantization error. Compare `Identity`, `KH`, `Random-B_l Null`, `ML-6 1-stage (b=64)`, `ML-6 Monarch-2 (b=64)`, `+V`, and `Per-Layer Dense KH+QC-5` reference!
   - **Inkling-2-Mini:** Unquantized FP64 & BF16 exactness on `L0` attention + depthwise conv (`2,304` distinct filters) + router/expert, plus W3/W4 MSE & output L2 (`Identity`, `KH`, `Random-B_l`, `ML-6 1-stage`, `ML-6 Monarch-2`).
   - **Gemma-4-E2B:** Unquantized FP64 & BF16 exactness on `L0` attention + MLP passing through all 3 post-RMSNorm gains, plus W3/W4 MSE & output L2 (`Identity`, `KH`, `Random-B_l`, `ML-6 1-stage`, `ML-6 Monarch-2`).
3. **Measured Overhead Microbenchmark:**
   - Measure actual wall-time CPU overhead of `F_KH^T (B_l^T y)` (1-stage & Monarch-2) vs the `W_down` / `W_gdp_out` matvec on `d=3072`, AND compute exact analytic full-52-layer FLOP% and BF16 RAM% vs W4 Dory checkpoint.
4. **3-Mode R4 Verification (`verify_r4.py`):**
   - Run `-I -B`, `-I -O -B`, `-I -B -W error` using `sys.executable` (which will be `$HOME/.venvs/aletheia-gpu/bin/python3`), confirm `0` bare `assert`s, `0` stderr bytes, 100% byte-identical `results_ml6.json` and `stdout` across all 3 modes, wall time `<120s` per mode, peak RSS `<5.5 GiB`, save `r4.json`.
5. **Write `FINDINGS.md` (`<=32L`):**
   - Clear `PASS` or `FALSIFIED` verdict on `KG-ML6A` and `KG-ML6B` (zero hedging!), compact exact tables (Dory `L0-5` + `L14`, Inkling `L0`, Gemma-4 `L0`, overhead table), SOP-25 mechanistic diagnosis if anything surprises, R4 3/3 receipt, and SHA-256 hashes of `PROTOCOL.md`, `results_ml6.json`, `r4.json`.
