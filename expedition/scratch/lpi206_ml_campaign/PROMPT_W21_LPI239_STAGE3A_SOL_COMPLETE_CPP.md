# LPI-239 Stage 3A (Resume & Complete) | Pure C++20 + AVX-512 `tidepool` Engine Build & Verification

A prior worker (`deepseek-v4.1-flash`) began building `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and wrote 4 initial headers (`src/config.hpp`, `src/codecs.hpp`, `src/kernels_scalar.hpp`, `src/kernels_avx512.hpp`, 1,177 lines total) before hitting its wall-clock deadline.

Your mission is to **audit those 4 files, complete the full standalone pure C++20 + AVX-512 `tidepool` binary under `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`, compile cleanly with GCC 16.2.1, and PASS all three Stage-3A gates (`scalar-check`, `simd-check`, and `data-audit`)** so Stage 3B can immediately run the 720-second head-to-head training and `G1-G6` kill-gate benchmark!

## Primary Binding Specifications (READ ALL THREE!)
1. **BINDING LOCKED CONTRACT (supersedes R1/R2 wherever they differ):**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`
2. **Base Architecture, Manual BPTT, Optimizer, Baselines, Layouts & Gates:**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md`
3. **Round-2 Verified Repairs (`R1-R5`), Continuous Circle Codec & Non-Collapse Metrics:**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md`
4. **Already-Staged `r3/` Corpus Receipt (`MANIFEST.json` is LIVE on disk!):**
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_R3_DATA_STAGED.md`
   Manifest path: `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json`

## Strict Requirements
1. **Audit existing 4 files in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`:** Keep everything that strictly matches `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`; fix or cleanly rewrite any mismatch (do NOT blindly trust uncompiled headers!).
2. **100% Pure C++20 + AVX-512 (zero Python/PyTorch/JAX/BLAS/third-party ML libs inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`):**
   - Standard C++20 STL + `<immintrin.h>` + `<omp.h>` ONLY.
   - Compile flags (Section 8): `g++ -std=c++20 -O3 -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra` with targeted AVX-512 dispatch (`__attribute__((target("avx512f,avx512bw,avx512dq,avx512vl,fma")))`) + portable scalar reference path.
3. **Exact Locked Physics & Math:**
   - Exact **`98,688` FP32 trainable parameters** across all three arms (`tidepool`, `ar`, `mdlm`).
   - `D2 A`: signed first-moment transport `mu_i` entering `m_i` with fixed gain `1.0` (`0` new params) AND exact manual BPTT adjoint for BOTH pressure solve + `mu_i` + synchronous scan + local encoder + `ar` + `mdlm`.
   - `D1 B`: chord exit rule + label-free online margin certificate (`CERTIFIED` iff `gap > 32 R_k kappa_fp`, zero certified decode flips).
   - `G3`: both `9x` max/RMS AND spectral participation / effective-rank / Feng `4/d^2` non-collapse checks.
   - `G4`: native symmetric RTN W4 G32 bit-packing + dequant + ternary probe + scalar parity check.
   - `G6`: zero-learned-param Reed-Solomon `F_16` MDS byte codec (`S^{63}`) AND continuous `8x8` circle visual codec (`E(v) = v e_0 + sqrt(1-v^2) e_1`, MSE + PSNR).
   - `4` reusable OpenMP training tapes fitting cleanly inside our `24 MiB` L3 cache, with deterministic thread-independent gradient accumulation.
   - Exact CLI grammar and `lpi239.stage3.v1` JSON receipt schema from Section 8 of `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`, wiring ALL modes (`scalar-check`, `simd-check`, `data-audit`, `pilot`, `train`, `evaluate`, `pack`, `replay`, `all`).
4. **Stage-3A Exit Gates (MUST ALL RETURN `status == "PASS"`!):**
   - Build `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` cleanly (`make`).
   - Run & verify PASS:
     ```bash
     [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode scalar-check --arm all --seed 23901 --threads 4 \
       --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/scalar_check.json
     [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode simd-check --arm all --seed 23901 --threads 4 \
       --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/simd_check.json
     [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --mode data-audit --arm all --seed 23901 --threads 4 \
       --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
       --out /tmp/tidepool_s3a_check --receipt /tmp/tidepool_s3a_check/data_audit.json
     ```
   - **STOP BEFORE 720s TRAINING!** Do NOT run `--mode train`, `--mode pilot`, or `--mode all` in this Stage-3A turn — we will run Stage 3B under `host_resource_guard.py --exec --min-mem-gib 12` immediately next!
   - **ZERO datasets/weights inside `expedition/` or `tidepool/`; ZERO em dashes in reports.**

## Output Deliverables
1. Verified compiled binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` + clean C++20 source tree under `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.
2. Concise Stage-3A build & verification report (`<= 60` lines, zero em dashes) at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_STAGE3A_CPP_BUILD.md`
   including file tree, binary SHA-256, exact `scalar-check` (param parity, FP64 FD worst relative error per arm, 3 negative fixtures, codecs, W4 parity), `simd-check` (AVX-512 vs scalar max abs/rel diff, 4-thread vs 1-thread determinism), and `data-audit` (`train`/`val` tuples & `shared32`) tables!
3. Compact `<= 10`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W21_LPI239_STAGE3A_CPP_BUILD.md`.
