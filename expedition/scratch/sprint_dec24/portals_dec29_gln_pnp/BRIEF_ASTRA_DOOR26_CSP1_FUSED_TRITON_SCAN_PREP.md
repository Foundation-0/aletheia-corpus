# Door 26 — Contractive `CSp(1)_{<=1}` (`alpha_t * U_t`) + Fused Triton Parallel-Scan Kernel (Exact SOP-25 Fix to Door 23 `KG-2` & `KG-3`, CPU Prep + Preregistration)

**Context & Ground Truth (SOP-25 Expectation-Mismatch Inversion from Door 23 Live RTX 3080 GPU Run):**
Door 23 (`shtuka_legs_door/door23_shtuka_stage2_real_lm_mqar/gpu/STAGE1_VERDICT.json`) proved:
1. **CONFIRMED REAL-TEXT WIN (`KG-5 PASS`, 3/3 seeds on real WikiText-2):** Differential-LR zero-shock guided capacity expansion beat equal-wall-clock Full-Size From-Scratch by **`-0.0512 / -0.0739 / -0.0617 bpb`** (`+75 / +82 / +76` extra steps), Naive Freeze (`3/3`), and Single Cosine (`3/3`), with `9/9` exact `0.0` logit/loss shock!
2. **EXACT ROOT CAUSE OF `KG-3 KILL` (`+0.401..+0.426 bpb` behind `Control_DiagLinearSSM` on WikiText-2):** Unitary `SU(2)` has spectral radius `|lambda| = 1` (zero selective forgetting — ideal for lossless `S_4` group composition in Door 8B `100.00%` at `L=1024`, but unable to decay stale context on real natural text!). Meanwhile LogDet calibration helped (`-0.0213 bpb` vs uncalibrated `SU(2)`), and Hybrid beat RoPE on 2/3 seeds (`-0.690`, `-0.214 bpb` at `L=1024`).
3. **EXACT ROOT CAUSE OF `KG-2 KILL` (`0.165x` real RTX 3080 `tok/s` despite `2.82x` fewer FLOPs at `L=1024` and `4.71x` fewer at `L=2048`):** Eager PyTorch `log2(L)` Blelloch scan dispatches `10-11` separate Python/CUDA kernel passes per layer, losing to fused PyTorch SDPA (`Control_RoPE_Transformer`) purely on memory-bandwidth / kernel-launch overhead!

**THE EXACT SOP-25 STRUCTURAL FIX (`Door 26`):**
1. **Algebraic Upgrade (`SU(2)` -> Contractive Conformal Quaternions `CSp(1)_{<=1}`):**
   - Replace unit-norm `U_t in SU(2)` with **`M_t = alpha_t * U_t`**, where `alpha_t = sigmoid(w_alpha^T x_t + b_alpha) in (0, 1]` is a per-head input-dependent selective contraction gate and `U_t in SU(2)` is a unit quaternion `q_t = (w_t, x_t, y_t, z_t)` (`||q_t|| = 1`)!
   - **Exact closed-form associative binary operator** on `(a_t, b_t)` where `a_t = alpha_t * q_t` (a single 4-vector quaternion with norm `alpha_t <= 1`!) and `b_t in R^4` (state inject, viewed as a quaternion!):
     $$(a_2, b_2) \circ (a_1, b_1) = (a_2 \otimes a_1,\; a_2 \otimes b_1 + b_2)$$
     where `\otimes` is Hamilton quaternion multiplication!
   - **LOOK AT THAT MAGIC:**
     - **ZERO extra state size** (`a_t` is STILL just 4 scalars `(w, x, y, z)` with `||a_t|| = alpha_t <= 1`!!).
     - When `alpha_t -> 1`, it recovers exact unitary `SU(2)` (`100%` lossless `S_4` group composition!).
     - When `U_t = (1, 0, 0, 0)` (identity rotation), it recovers **EXACT** `Control_DiagLinearSSM` (`h_t = alpha_t h_{t-1} + b_t`)!! So `CSp(1)_{<=1}` is a **STRICT ALGEBRAIC SUPERSET** of BOTH `SU(2)` AND `DiagLinearSSM`!
     - **Exact stable LogDet / energy norm:** `||a_2 \otimes a_1|| = alpha_2 * alpha_1 <= 1` (contractive — guaranteed non-exploding for ANY sequence length `L -> infty`!).
2. **Systems Upgrade (Single-Pass Fused Triton Chunked Parallel-Scan Kernel — Forward + Backward!):**
   - Implement a **real, clean, SRAM-fused Triton forward + backward kernel** (`triton_csp1_scan.py`) using `triton` (`3.9` installed in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`) via **chunked parallel scan** (e.g., chunk size `C = 64` or `128`: each Triton program loads one chunk `(a[0..C-1], b[0..C-1])` of `4`-float quaternions into registers/SRAM, runs intra-chunk associative scan (`tl.associative_scan` or register loop), emits chunk summary `(A_chunk, B_chunk)`, scans the `L/C` chunk summaries (`<=32` chunks at `L=2048`!), and applies inter-chunk prefix in 1 fused pass — cutting memory round-trips from `O(log2(L))` to **`O(1)`**!).
   - Provide an exact pure-PyTorch reference implementation (`csp1_scan_ref`) AND verify exact forward + backward gradient parity on CPU (`max_abs_err < 1e-5` vs FP64 sequential reference) + static syntax/import check of the Triton kernel (ZERO GPU execution during this prep job — `CUDA_VISIBLE_DEVICES=""` is set! Write a clean self-test mode `--check-triton-on-gpu` inside `run_door26_gpu_bench.py` that validates Triton vs PyTorch autograd to `< 1e-4` as Step 0 of `KG-1` on the RTX 3080!).
   - **CRITICAL TRITON SAFETY:** Make sure the Triton kernel handles arbitrary `L` (including `128, 256, 512, 1024, 2048`), uses `TRITON_DEFAULT_FP_FUSION=0` or standard `fp32` accumulators for determinism, supports `torch.autograd.Function` backward pass (exact reverse-time conjugate-quaternion recurrence!), and never allocates `O(L^2)` buffers.

**STRICT RULES FOR THIS PREP WORKER:**
1. **ZERO GPU EXECUTION (`CUDA_VISIBLE_DEVICES=""` is set).** Do NOT invoke CUDA or Lean `lake build` in this job.
2. **NO-CLAUDE-ON-ML (`H4`)** — you are `gpt-6.3-astra`.
3. **Device allowlist:** Accept `("NVIDIA GeForce RTX 3080", "GeForce RTX 3080", "NVIDIA GeForce RTX 3080 Laptop GPU")`.
4. **Reuse the exact pinned Salesforce WikiText-2 offline snapshot** from Door 23 (`door23_shtuka_stage2_real_lm_mqar/door23_data.py`) AND Door 8B's non-Abelian `S_4` group-composition task!

## Mission — Design, Implement, Seal & CPU-Verify Door 26 (`CSp(1)_{<=1}` + Fused Triton Scan)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door26_csp1_fused_triton/`

### Arms (Strictly Parameter-Matched Within `<= 0.5%` Around `139,584` Params!)
1. **`CSp1_LogDet_Pure`**: Contractive conformal quaternion `alpha_t * U_t` (`CSp(1)_{<=1}`) + LogDet `H*=A^{-1}` calibration + fused Triton scan (CPU ref on CPU, Triton on CUDA).
2. **`CSp1_LogDet_Hybrid`**: `CSp(1)_{<=1}` + LogDet + causal local sliding-window attention (`w = 32` or `64`).
3. **`Control_RoPE_Transformer`**: Standard causal Transformer (RoPE + RMSNorm + SwiGLU + fused PyTorch SDPA).
4. **`Control_DiagLinearSSM`**: Matched diagonal gated linear recurrence (also using a fair fused/fast scan so throughput comparison is 100% honest!).
5. **`Control_UnitarySU2`**: Exact Door-23 unitary `SU(2)` (`alpha_t = 1` fixed) — directly isolates the exact gain from selective contraction `alpha_t in (0, 1]`!

### Preregistered Stage-2B GPU Tasks (`< 540s` Total on RTX 3080, `< 4 GiB` VRAM, Full NVML Telemetry)
- **Task 1 — Real RTX 3080 Forward + Backward Triton Throughput & Energy (`L = 128, 512, 1024, 2048`):** First verifies exact Triton vs PyTorch autograd parity (`fwd < 1e-4`, `bwd < 1e-3`, zero NaN/Inf, causal `0.0`), then benchmarks real RTX 3080 `tok/s` AND `tok/J` (`nvidia-smi` NVML polling) across all 5 arms!
- **Task 2 — Real WikiText-2 Causal LM & Length Extrapolation (`L_train = 128 -> L = 128, 512, 1024`, 3 seeds):** Directly tests whether `CSp(1)_{<=1}` closes and BEATS the `+0.40 bpb` gap to `Control_DiagLinearSSM` while preserving the `-0.2..-0.7 bpb` extrapolation advantage over `Control_RoPE_Transformer`!
- **Task 3 — Non-Abelian `S_4` Composition (`L_train = 16 -> L = 256, 1024`, 3 seeds):** Directly tests whether `CSp(1)_{<=1}` (which can learn `alpha_t -> 1`!) RETAINS **`> 95%` (`~100%`)** non-Abelian `S_4` composition where `Control_DiagLinearSSM` AND `Control_RoPE_Transformer` fail (`~4%` chance)!
  - **THIS IS THE KILLER DUAL-DOMAIN TEST:** Can ONE single `O(L)` architecture simultaneously (a) match/beat `DiagLinearSSM` on real natural language **WikiText-2**, (b) crush BOTH `DiagLinearSSM` AND `RoPE Transformer` on non-Abelian `S_4` at `L=1024`, AND (c) beat `RoPE Transformer` on real RTX 3080 `tok/s` and `tok/J` at `L=1024, 2048` via the fused Triton scan?!

### Explicit Preregistered Kill Gates (`PREREG_DOOR26_STAGE2B.md`)
- **`KG-1`:** Exact algebraic & causal parity (`0.0` causal leakage, `CSp(1)` associative scan exact vs FP64 `< 1e-5`, exact quaternion norm contraction `||a_2 * a_1|| = alpha_2 * alpha_1`, Triton-vs-PyTorch fwd `< 1e-4` & bwd `< 1e-3` on GPU).
- **`KG-2`:** Real RTX 3080 GPU speedup via fused Triton scan: `CSp1_LogDet_Pure` achieves **`>= 1.5x` real `tok/s` AND `>= 1.4x` `tok/J`** vs `Control_RoPE_Transformer` at `L = 2048` (and reports exact ratios at `L = 128, 512, 1024, 2048` honestly!).
- **`KG-3`:** Real WikiText-2 quality: `CSp1_LogDet_Pure` or `CSp1_LogDet_Hybrid` beats `Control_UnitarySU2` by **`>= 0.25 bpb`** across `3/3` seeds AND is within `<= 0.05 bpb` of (or beats!) `Control_DiagLinearSSM` at `L = 128, 512, 1024`.
- **`KG-4`:** Non-Abelian `S_4` at `L = 256, 1024`: `CSp1_LogDet_Pure` achieves **`>= 95%`** exact accuracy across `3/3` seeds while `Control_DiagLinearSSM` and `Control_RoPE_Transformer` remain `< 20%` (proving simultaneous language + non-Abelian algebraic capability!).
- **`KG-5`:** Clean NVML telemetry, `< 4 GiB` peak VRAM, `exit_allocated_bytes == 0`, finite outputs.

## Deliverables (in `door26_csp1_fused_triton/`)
1. `triton_csp1_scan.py` (fused Triton fwd+bwd + exact PyTorch CPU/FP64 ref), `csp1_models.py`, `door26_tasks.py`, `run_door26_gpu_bench.py`, `verify_door26_exact.py`, `test_door26.py`.
2. R4 3/3 byte-identical verification (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s), unit tests PASS, and `--device cpu --smoke` deterministic replay (`STAGE1_VERDICT.json` with `verdict: "CPU_SMOKE_ONLY"`).
3. Sealed `PREREG_SHA256SUMS` & `SHA256SUMS` (`sha256sum -c` 100% OK).
4. `DOOR26_CSP1_TRITON_PREP_REPORT.md` with exact parameter table, modeled FLOPs, R4 3/3 & CPU smoke numbers, and exact `host_resource_guard.py` copy-paste command to run `--device cuda` on RTX 3080 Laptop GPU!
