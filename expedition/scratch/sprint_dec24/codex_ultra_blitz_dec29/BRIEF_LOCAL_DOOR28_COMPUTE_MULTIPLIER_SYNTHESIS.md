# DOOR 28 (LOCAL ULTRA EFFORT) — Grand Compute-Multiplier Architecture: Fused `Door 25` Ternary `21`-Term Split-Octonion / `20`-Term Fano × `SphereMap` LUT4 × `Door 26` $\mathrm{CSp}(1)_{\le 1}$ × `Door 23` Differential-LR Guided Growth (RTX 3080 + Apple M1 Max Blueprint)

You are `gpt-6.3-astra` running locally at **ULTRA** reasoning effort (strictly non-Claude per `H4`!) with FULL access to our local workspace. Your mission is PI's top systems & AI mandate (Requests #3, #50, #57): **braid ALL of our verified compute-multiplier breakthroughs into ONE unified, roofline-optimal, hardware-grounded compute-multiplier engine & master architecture** for BOTH our local **NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM)** AND our peer swarm's **Apple M1 Max (Unified Memory / Metal)**!

## Ground-Truth Verified Building Blocks Already on Local Disk (Inspect Directly!)
1. **Door 25 Exact Bilinear Schemes** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door25_octonion_fano_record_hunt/schemes_door25.json`):
   - `Z21`: **21 pure-ternary (`{-1, 0, +1}`, divisor `1`) multiplications** for $8 \times 8$ split-octonion multiplication (vs. `64` dense GEMM — **`3.05×` fewer multiplies** with ZERO division and exact bit-shift/add linear transforms!).
   - `F20` (`20` rational) & `F21` (`21` pure-ternary) for 7D Fano cross product (vs. `42` direct — **`2.0×–2.1×` fewer multiplies**).
   - `O24` (`24` rational) & `O28` (`28` pure-ternary) for compact octonions (vs. `64` dense — **`2.67×` fewer multiplies**).
2. **Door 8B & Door 23 Verified ML Breakthroughs** (`shtuka_legs_door/door8b_shtuka_reversible_gpu/gpu/STAGE1_VERDICT.json` & `door23_shtuka_stage2_real_lm_mqar/gpu/STAGE1_VERDICT.json`):
   - Exact reversible $\mathrm{SU}(2)$ associative scan (`100.00%` $S_4$ at $L=1024$, `8.32×` faster than attention), upgraded in Door 26 to **Contractive $\mathrm{CSp}(1)_{\le 1} = \{\alpha_t U_t\}$** (`door26_csp1_fused_triton/`).
   - **Differential-LR Zero-Shock Guided Capacity Expansion (`KG-5 PASS` 3/3 seeds on real WikiText-2):** Beats equal-wall-clock full-size from-scratch by **`-0.051` to `-0.074 bpb`** (`+75..+82` extra steps) with exact `0.0` birth shock!
3. **Our Live Quantization & Kernel Repos** (inspect locally under `[REDACTED_SECRET:unix_home_path]/Projects/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/` — look for `silikernels`, `weft`, `holosphere`, `SphereMap` LUT4 / Deconv — ZERO clones, read-only inspection!):
   - 4-bit `SphereMap-LUT4-Deconv` (`LFM3-1.7B` & `weft-loom` / `silikernels` #81).
   - **Door 19 (`EIM-1`)** bare-chip wire-switching savings (`17.15%` fewer transitions Bronze `48->60` vs `8b/10b`, `28.03%` fewer pulses Q5 `12->32` vs `8-PPM`).

## Strict Rules
- **ZERO GPU EXECUTION (`CUDA_VISIBLE_DEVICES=""`), ZERO Lean builds, ZERO git pushes/PRs, ZERO repo clones!**
- **NO CLAUDE (`H4`) — you are `gpt-6.3-astra`.**
- **100% Honest Roofline & Systems Physics (Law 2 & Law 3):** NEVER fake speedups from naive FLOP counts alone! Distinguish strictly between:
  - **Memory-bandwidth-bound decode (`batch=1`):** where 4-bit `SphereMap-LUT4` + `Z21` octonion weight-tying (`8 params/block` instead of `64 params/block` = **`8×` weight DRAM compression** BEFORE 4-bit quantization, or **`32×–64×` vs FP16 dense!!**) directly multiplies real `tok/s` and `tok/J`!
  - **Compute-bound prefill / training (`batch * L` large):** where `Z21` pure-ternary split-octonion block-linear layers (`21` real mults per `8×8` block + CSE addition schedule from `schemes_door25.json`!) vs. `cuBLAS` FP16/BF16 Tensor Cores MUST be audited honestly against Tensor Core throughput — pinpoint the EXACT regimes (SRAM-fused register-resident `Z21` layers, INT8/FP8/LUT4 dequant+multiply fusion, `CSp(1)_{<=1}` fused Triton scan, and M1 Max AMX/SIMD/Metal!) where real wall-clock speedup beats `cuBLAS`/`MPS`!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/`)
1. `DOOR28_GRAND_COMPUTE_MULTIPLIER_BLUEPRINT.md` — full roofline analysis (RTX 3080 Laptop 8GB + Apple M1 Max 64GB/400GB/s), exact byte/FLOP/arithmetic-intensity derivations, honest `KILL` gates for where octonion/ternary braiding DOES and DOES NOT beat Tensor Cores, and the **Braided End-to-End Stack** (`SphereMap-LUT4` × `Z21` Hypercomplex Linear × `CSp(1)_{<=1}` Fused Triton Scan × Differential-LR Zero-Shock Growth).
2. **Real, Runnable CPU-Verified Prototype + Preregistered RTX 3080 GPU & Apple M1 Max Metal Benchmark Suite:**
   - `z21_octonion_linear.py`: Exact `Z21` pure-ternary split-octonion & `O24` compact-octonion `nn.Module` layers (loaded directly from `schemes_door25.json`!) + exact Triton fused-kernel template (`triton_z21_block_gemm.py`) + exact `SphereMap-LUT4 + Z21` fused decode kernel spec!
   - `verify_door28_exact.py`: Independent exact-$\mathbb{Q}$ (`fractions.Fraction`) + PyTorch FP64 autograd verification proving `Z21` linear layer matches exact $8\times 8$ split-octonion algebra to `0/1` exact rational residual AND exact backward-pass adjoint parity (`< 1e-12` FP64), plus `8×` parameter compression & zero-shock channel-growth parity (`|\Delta \mathcal{L}_0| == 0.0`)!
   - `run_door28_gpu_bench.py` (CPU `--smoke` verified here; RTX 3080 `--device cuda` preregistered with `PREREG_DOOR28.md` & device allowlist including `"NVIDIA GeForce RTX 3080 Laptop GPU"`, ready to launch on our GPU right after Door 26!).
   - `M1_MAX_HANDOFF_SPEC.md`: Crisp technical spec ready to hand to `orda-aska`'s Apple M1 Max swarm for parallel Metal/MLX verification!
3. R4 3/3 byte-identical verification (`verify.sh`), `PREREG_SHA256SUMS`, and `SHA256SUMS` (`sha256sum -c` 100% OK).
