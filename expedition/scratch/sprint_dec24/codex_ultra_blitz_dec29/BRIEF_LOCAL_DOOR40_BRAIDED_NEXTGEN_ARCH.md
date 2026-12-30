# Door 40: Grand Next-Gen Inference & Reasoning Braid — `Kalman_CSp1_Adjoint` × `Zorn 8D + LUT4` × `rank_bmm` × Deterministic Graph Co-Processor

## Context — Standing on Verified Live RTX 3080 Hardware Truth (SOP-22b + SOP-25)
Two live RTX 3080 Laptop GPU (8 GB VRAM, SM_86) benchmarks just completed on 2026-12-29:
1. **`Door 30` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_door26b_kalman_so3_triton/`):**
   - **5/5 KILL GATES PASSED LIVE ON RTX 3080** (`wall_s = 83.04s`, `0 B` exit leak, `329.6 MiB` peak allocated, `3,095` NVML samples):
   - **`100%` elimination of positive length-extrapolation drift** (`0.0000 bpb` vs `+0.9361 bpb` RoPE Transformer and `+0.1270 bpb` open-loop `CSp(1)`).
   - **`-0.184` to `-0.206 bpb`** better than matched Diagonal Linear SSM and **`-0.260` to `-0.284 bpb`** better than open-loop `CSp(1)` at `L=1024`.
   - **`3.69x` `tok/s`** and **`4.48x` `tok/J`** (`20,644.4 tok/J`) over matched RoPE Transformer at `L=2048`.
   - **`+95.1` to `+96.4 pp`** over RoPE and Diagonal Linear SSM on non-Abelian `2T` group composition (`L=256, 1024`).
2. **`Door 28` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/`):**
   - Live RTX 3080 paired measurement separated what **genuinely won** from what failed:
     - **`z21_q` LOST** (`0.974x` at `m=1`, `0.852x` at `m=16`, `KILL`) because Z21 packing overhead outweighs its savings at decode.
     - **`zorn_q` (`Zorn 8D + LUT4` quantized decode projection) WON `21/21` WITH `2.140x` PAIRED SPEEDUP** at `m=1, n=4096, k=4096` (`1.664x` first pass; **`1.308x`, `21/21` wins** at `m=16`)!
     - **`rank_bmm` structured training WON at `m=1024, n=4096, k=4096`**: **`1.153x`** faster than free dense (`3,955.6 us` vs `4,561.9 us`)!
     - **Fused `CSp(1)` Triton scan** crushed doubling by **`33.2x`** at `L=2048` (`325.6 us` vs `10,818.6 us`).

## Objective (SOP-22b Survivor Braiding + PI Deterministic Graph Co-Processor Vision)
Build, mathematically verify, CPU-verify, offline-Triton-compile (SM_86), and SHA-256 preregister for a single-pass live RTX 3080 run (`<= 350s`, `< 4 GiB` VRAM) the **Braided Four-Pillar Next-Gen Architecture**:
1. **Pillar 1 — Calibrated Observer Recurrent Core (`Kalman_CSp1_Adjoint`):**
   - Inherit the verified `PGL_2` Möbius-Riccati Kalman–`CSp(1)` + `SO(3)` adjoint Triton scan from `door30_door26b_kalman_so3_triton/` (inspect and reuse its exact verified equations and Triton kernel mechanics — ZERO regressions on drift = `0.000 bpb` or non-Abelian `2T`!).
2. **Pillar 2 — `Zorn 8D + LUT4` Decode Weight Compression & Fused GEMV Projection:**
   - Replace dense decode linear projections (QKV/gate/FFN/output) with the verified **`zorn_q` (`Zorn 8D + LUT4`)** kernel from `door28_compute_multiplier_synthesis/` (ZERO `Z21` overhead in decode!) AND quantify the exact **multiplicative speedup** when braiding `Kalman_CSp1_Adjoint` (`3.69x tok/s`, `4.48x tok/J` at `L=2048`) WITH `zorn_q` (`2.14x` decode GEMV) inside a single unified decode step (`prefill + autoregressive cached step`, `L=256, 1024, 2048`)!
   - Also check whether **`rank_bmm`** structured factorized projection composes cleanly with `Kalman_CSp1_Adjoint` during training (`m=1024`) AND converts cleanly to `zorn_q` for inference without quality collapse (quantization-aware / post-training exact reconstruction error check!).
3. **Pillar 3 — Deterministic Graph Co-Processor Sidecar (Typed Exact Symbolic / Graph State Layer):**
   - Per PI's architectural insight: give the probabilistic/continuous `Kalman_CSp1_Adjoint` backbone an explicit, lightweight **Deterministic Graph Co-Processor (`GraphSidecar`)** for structured deterministic tasks that are antithetical to purely probabilistic weights:
     - Exact typed directed-graph / state-machine / exact-integer-arithmetic & relational-path queries (multi-hop graph reachability, shortest path, cycle/parity/order checks, exact multi-digit carry-propagating arithmetic, variable-binding / entity-state tracking across `L=256..4096` tokens where standard transformers & pure SSMs drift or hallucinate!).
     - Clean **Confidence / Kalman-Innovation Routing Gate**: the `Kalman_CSp1_Adjoint` core ALREADY computes exact geometric innovation / Riccati uncertainty $P_t$ (calibrated observer residual!) at every token! Use that **native Riccati covariance / innovation signal** (not a bolted-on heuristic!) to route/verify deterministic graph commitments and abstain/query the exact `GraphSidecar` when deterministic constraints are active!
     - **CRITICAL SCIENTIFIC INTEGRITY CHECK (Laws 2, 3, 4 & SOP-25):** Prove ZERO leakage / ZERO cheating! Compare **matched parameter-budget & matched token-interface baselines**:
       - `Control_RoPE_Transformer` (plain)
       - `Control_DiagLinearSSM` (plain)
       - `Control_Kalman_CSp1_Only` (no `GraphSidecar`, no `zorn_q`)
       - `Control_RoPE_Plus_GraphSidecar` (fair ablation: does the `GraphSidecar` alone explain everything, OR does the **braid `Kalman_CSp1_Adjoint × GraphSidecar`** beat BOTH `Kalman_CSp1_Only` AND `RoPE_Plus_GraphSidecar` via cleaner routing / `O(1)` length generalization / zero drift / higher `tok/J`?!)
       - `Control_Destructive_Interference_Check` (explicitly test if `zorn_q` LUT4 quantization degrades `Kalman_CSp1_Adjoint` Riccati precision or `2T` non-Abelian accuracy! If quantizing the `CSp(1)` state gates hurts stability while quantizing FFN/output projections preserves `100%` accuracy and yields speedup, **discover and formalize that exact Mixed-Precision Algebraic Boundary** — DO NOT hide destructive interference!).
4. **Pillar 4 — Rigorous Preregistered Live RTX 3080 Benchmark Harness (`run_door40_gpu_bench.py`) & Exact CPU/Triton Verification:**
   - **DO NOT touch the GPU during this design/build phase (`CUDA_VISIBLE_DEVICES=""`)!**
   - Build & verify everything on CPU (`verify_door40_cpu.py` + `verify_door40_kernels.py` with `TRITON_INTERPRET=1` + offline SM_86 Triton compile check using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, ZERO bare `assert`s, R4 3/3 PASS!).
   - Write an airtight, SHA-256 sealed `PREREG_DOOR40.md` + `run_door40_gpu_bench.py` (`--device cpu --smoke` verified passing now; `--device cuda` ready for a single-pass `<= 340s`, `< 4 GiB` VRAM live RTX 3080 run with live NVML telemetry, `exit_allocated_bytes == 0`, strict quantitative kill gates `KG-1..KG-6` including a **Destructive-Interference Gate** and a **Matched-Control Braid Gain Gate**!).

## Hard Operational Constraints
- **ZERO GPU access during build (`CUDA_VISIBLE_DEVICES=""`) and ZERO Lean (`lake build`).**
- Keep RAM `< 2 GiB`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/Triton/NumPy checks.
- Reuse cached local data from `door30_door26b_kalman_so3_triton/data/` (symlink or read-only path; do NOT download gigabytes).
- Zero bare `assert`s; R4 3/3 clean (`-I -B`, `-I -O -B`, `-I -B -W error`); seal with `SHA256SUMS`.

## Required Deliverable
Write the complete blueprint, exact algebraic boundary theorems, CPU/Triton verification receipts, matched-control ablation design, and live RTX 3080 launch instructions to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door40_braided_nextgen_arch/DOOR40_BRAIDED_NEXTGEN_ARCH_REPORT.md`
