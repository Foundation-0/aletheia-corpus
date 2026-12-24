# LPI-239 Stage 3A | Build & Verify Pure C++20 + AVX-512 `tidepool` Engine (Zero PyTorch/JAX/BLAS)

You are building **`tidepool`**, our from-scratch, 100% pure C++20 + AVX-512 bare-metal spherical relaminarizing diffusion engine AND two exact-parameter-matched pure C++20 baselines (`ar` Euclidean Transformer and `mdlm` Euclidean Masked Diffusion LM) in ONE single standalone binary under `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.

## Primary Binding Specifications (READ ALL THREE!)
1. **BINDING LOCKED CONTRACT (supersedes R1/R2 wherever they differ):**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`
2. **Base Architecture, Manual BPTT, Optimizer, Baselines, Layouts & Gates:**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md`
3. **Round-2 Verified Repairs (`R1-R5`), Continuous Circle Codec & Non-Collapse Metrics:**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md`

## Host Silicon & Toolchain
- CPU: Intel Core i9-11900H (11th Gen Tiger Lake, 8 cores / 16 threads, FULL AVX-512F/BW/DQ/VL + FMA, L1d 48 KiB/core, L2 1.25 MiB/core, L3 24 MiB shared).
- Compiler: `g++ (GCC) 16.2.1`.
- Required flags (Section 8 of locked contract): `-std=c++20 -O3 -fopenmp -fno-fast-math -ffp-contract=off` with targeted AVX-512 ISA dispatch (`__attribute__((target("avx512f,avx512bw,avx512dq,avx512vl,fma")))`) alongside a clean portable scalar fallback so `--mode simd-check` compares AVX-512 vs scalar directly!

## Strict Rules
1. **ZERO Python, PyTorch, JAX, ONNX, BLAS, or third-party math/ML libraries** inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`. Standard C++20 STL + `<immintrin.h>` + `<omp.h>` ONLY!
2. **NEVER** place dataset files or weights inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` or `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.
3. **ZERO em dashes** in any markdown/report/comment file you produce.
4. **Exact `98,688` FP32 trainable parameters** across ALL three arms (`tidepool`, `ar`, `mdlm`), verified programmatically.
5. Implement EVERY locked arbitration from `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`:
   - `D2 A`: signed first-moment transport `mu_i` entering `m_i` with fixed gain `1.0`, zero new parameters, PLUS its exact manual BPTT adjoint (verified to `< 1e-5` / spec tolerance against FP64 central finite differences!).
   - `D1 B`: chord exit rule + label-free online margin certificate (`CERTIFIED` iff `gap > 32 R_k kappa_fp`, zero certified decode flips).
   - `G3`: both `9x` max/RMS activation ratio AND spectral participation / effective-rank / Feng `4/d^2` non-collapse checks.
   - `G4`: native symmetric RTN W4 G32 quantization + ternary probe (no runtime quant library — pure C++20 bit-packing + scalar parity oracle).
   - `G6`: zero-learned-parameter Reed-Solomon `F_16` MDS byte codec (`S^{63}`) AND zero-learned-parameter continuous `8x8` pixel-grid circle codec (`E(v) = v e_0 + sqrt(1-v^2) e_1` on `S^{63}`, MSE + PSNR external metric).
   - `4` reusable OpenMP training tapes (Section 5 of locked contract, deterministic thread-independent gradient accumulation!).
   - Exact CLI grammar and `lpi239.stage3.v1` JSON receipt schema from Section 8 of `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` (including `--mode scalar-check|simd-check|data-audit|pilot|train|evaluate|pack|replay|all`).

## Clean Modular Project Structure (`[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`)
Organize cleanly (e.g., `Makefile`, `src/main.cpp`, `src/config.hpp`, `src/codecs.hpp`, `src/kernels_scalar.hpp`, `src/kernels_avx512.hpp`, `src/tidepool_model.hpp`, `src/baselines.hpp`, `src/optimizer.hpp`, `src/quant_w4.hpp`, `src/data_loader.hpp`, `src/checks.hpp`, `src/runner.hpp`, `src/json_receipt.hpp`) so the codebase is readable, auditable, and ready to publish to `Moissanite-Labs` once Stage 3B completes!

## Stage-3A Mandatory Verification Gates (DO NOT SKIP ANY!)
1. Build `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` cleanly (`make -j4`, zero warnings or clean `-Wall -Wextra`).
2. Run **full `scalar-check`**:
   ```bash
   [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode scalar-check --arm all --seed 23901 --threads 4 \
     --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/scalar_check.json
   ```
   Verify **100% PASS** (`status == "PASS"`):
   - Exact `98,688` trainable param count on `tidepool`, `ar`, and `mdlm`.
   - Analytical BPTT vs FP64 central finite differences passing across ALL THREE arms (`tidepool` including `D2 A` `mu_i`, pressure solve, viscosity/routing/braking, synchronous scan; `ar`; and `mdlm`).
   - All three negative fixtures from Section 6 passing: (a) sign-flip fixture proves `S` is blind while `mu_i` separates, (b) radial wrong-still fixture caught by `D1 B` margin certificate, (c) rank-1 collapse fixture caught by `G3` participation/correlation check.
   - Reed-Solomon byte codec (`0/256` errors, exact `sqrt(3/8)` margin) AND continuous circle visual codec (`v = -1 + j/100` for `j=0..200`, clean `MSE <= 1e-12`, perturbation tests in `{0.01, 0.05, 0.1, 0.2}`).
   - Native W4 G32 pack/unpack & dequant parity check.
3. Run **full `simd-check`**:
   ```bash
   [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode simd-check --arm all --seed 23901 --threads 4 \
     --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/simd_check.json
   ```
   Verify **100% PASS**: AVX-512 kernels match scalar reference within strict tolerance AND `threads=4` gradient accumulation matches `threads=1` deterministically!
4. If `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json` already exists on disk by the time you finish step 3, ALSO run:
   ```bash
   [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode data-audit --arm all --seed 23901 --threads 4 \
     --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
     --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/data_audit.json
   ```
   and confirm `status == "PASS"`.
5. **STOP BEFORE FULL 720s TRAINING!** Do NOT run `--mode train`, `--mode pilot`, or `--mode all` in this Stage-3A turn — we will run the full 720s Stage-3B head-to-head benchmark under `host_resource_guard.py` immediately once Stage 3A passes!

## Output Deliverables
1. Verified compiled binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` + clean modular C++20 source tree under `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.
2. Concise Stage-3A build & verification report (`<= 60` lines, zero em dashes) at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_STAGE3A_CPP_BUILD.md`
   listing file tree, compiler flags, binary SHA-256, exact `scalar-check` / `simd-check` / (`data-audit` if present) metric values and pass/fail tables, and confirmation that `--mode all` is wired and ready for Stage 3B.
3. Compact `<= 10`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W21_LPI239_STAGE3A_CPP_BUILD.md`.
