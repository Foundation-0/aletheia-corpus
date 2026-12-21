You are executing **Wave 2A-Kernel (`open-dcoder-0.5B` AVX-512 `M`-Tiled GEMM Optimization + Staging)** inside the EXISTING experiment directory `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp/`.

CONTEXT (already completed and verified on disk):
- `KG-ODC-1` **PASS**: `PCWSC-VB` achieved `3.044x` compression (`414.0 MB` vs `1.26 GB` BF16), `0.000248 / 0.001171 / 0.006192` KL at 20%/50%/80% masking (`104.78x` and `5.18x` better than byte-matched `RandProt-Q4` at 50%/80%!).
- `KG-ODC-2` **PASS**: `PACT` achieved `2.337x` (`FP32`) and `2.455x` (`PCWSC-VB`) speedup over `Stock-64` while tripling executable Python pass rate (`3/10` vs `1/10`, `D2 = 0.8413`, `1.54%` pad, beating `A1-Random` `2/10` and `RandProt-Q4` `1/10`).
- `KG-ODC-3` ONLY missed `1.25x` FP32 speedup by `18.5 ms` (`322.55 ms` = `1.178x` FP32, target `<= 304.02 ms`, while ALREADY passing `2.514x` BF16, `62.63%` peak RSS saved, `2.73e-11` KL vs expanded, `64/64` top-1!).

CRITICAL RULES:
- Do NOT recompute GPTQ or re-run the already-finished FP32/Base/Rand/H128 evaluations unless needed for verification! Reuse the saved `PCWSC-VB` packed artifact and evaluation harness in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp/`.
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` (`OMP_NUM_THREADS=4`).
- Keep `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. Do NOT upload to Hugging Face yet (coordinator runs final `apros` README + `publish_hf_artifact.sh`).
- ZERO bare `assert`s; enforce R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`). ZERO em dashes (`—`) in report.

EXECUTION PLAN:
1. **Optimize `kernel.cpp` for Diffusion Multi-Token GEMM (`M = 86` sequence tokens per forward!):**
   - Inspect the existing `kernel.cpp` in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp/`.
   - Because a diffusion forward processes all `M` tokens simultaneously (`[M, K] x [K, N]`), implement **AVX-512 `M`-tiled register-blocked GEMM** for both packed `W4` (G32 signed INT4) and packed `W8` (G128 INT8):
     - Unpack each group-32 `W4` (or group-128 `W8`) weight block ONCE into AVX-512 FP32 vectors (`zmm`), and accumulate across `M_tile = 6` or `8` token rows simultaneously (`_mm512_fmadd_ps`) so weight unpacking and DRAM/L2 reads are amortized `6x–8x`!
     - Also tile over output columns (`N_tile = 2` or `4` rows of `W`, or transpose/pack `W` into `[N/16, K/32, ...]` layout at load time — keeping peak RSS `<= 1.48 GB` / `>= 60%` below FP32 `3.77 GB`!), use `_mm_prefetch`, clean OpenMP static/guided scheduling across output blocks, and fast AVX-512 FP32 accumulation (zero INT8 activation approximation so KL vs expanded stays `<= 1e-7`!).
   - Compile with `-O3 -march=native -ffast-math`? Wait: avoid `-ffast-math` if it hurts NaN/Inf safety; test `-O3 -march=native -funroll-loops -fno-trapping-math -fopenmp -shared -fPIC` and confirm `KL <= 1e-7` and `64/64` top-1 agreement vs expanded!
2. **Re-Benchmark `KG-ODC-3` Fairly (Same 4-core i9-11900H, 86 sites, 64 predictions, 1 warmup + median of 5, fresh process `ru_maxrss`):**
   - Run Native FP32, Native BF16, Expanded `PCWSC-VB`, and **Optimized Packed `PCWSC-VB`** back-to-back in the same run so host load is matched!
   - Confirm ALL `KG-ODC-3` sub-gates:
     - `Packed PC` speedup `>= 1.25x` vs Native FP32 AND `>= 2.5x` vs Native BF16 (aim for `>= 1.6x–2.2x` FP32!).
     - Peak RSS reduction `>= 60%` vs Native FP32.
     - KL vs expanded `<= 1e-7` and `64/64` top-1 exact match.
3. **End-to-End Packed `PCWSC-VB + PACT` Live Verification (10 Python tasks):**
   - Run the 10 executable Python tasks through the **actual Optimized Packed C++20 `PCWSC-VB + PACT`** path (confirming identical `3/10` pass rate, real end-to-end wall speedup vs FP32 `Stock-64`, `D2 >= 0.90 * Stock-64`, and `< 25%` pad!).
4. **IF ALL 3 GATES (`KG-ODC-1`, `KG-ODC-2`, `KG-ODC-3`) PASS — Stage Consumer-Ready HF Release:**
   - Stage cleanly under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/`:
     - `model_q4_pcwsc_vb.safetensors` (the `PCWSC-VB` packed weights, `414.0 MB`, `3.044x` smaller than BF16)
     - Upstream `config.json`, tokenizer files, `generation_config.json` (copied cleanly from pinned `d0d86d5b99960c05258bb1f8265dd91564dbac67` without raw BF16 weights!)
     - `kernel.cpp` + `build_kernel.sh` (self-contained C++20 AVX-512 + clean portable OpenMP C++20 fallback if `!defined(__AVX512F__)` so any x86/ARM consumer can compile and run!)
     - `run_open_dcoder.py` (clean standalone CLI supporting `--prompt`, `--sampler pact|dssc|stock`, `--steps`, `--tau`, `--packed` / `--expanded`, zero internal IDs, zero bare asserts!)
     - `NOTICE_UPSTREAM_LICENSE.txt` (full Apache-2.0 upstream license notice citing `fredzzp/open-dcoder-0.5B` at `d0d86d5b99960c05258bb1f8265dd91564dbac67`)
     - `BENCHMARK_RECEIPT.json` (all exact verified numbers: Paper 2 layer tomography, 4-way quant KL/bytes, 10-task Python pass@1/NFE/wall/D2, AVX-512 packed vs FP32/BF16 ms/RSS/KL, R4 parity)
     - `SHA256SUMS` (covering every file in the staged directory)
   - Smoke-test `run_open_dcoder.py --packed --sampler pact` directly from the staged directory AND verify R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) + AST 0 bare asserts + `sha256sum -c SHA256SUMS`!

OUTPUT:
Write a concise report (<= 45 lines, ZERO em dashes) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_WAVE2A_AVX512_STAGE.md`
recording exact before/after packed ms, speedups vs FP32 & BF16, peak RSS, packed-vs-expanded KL, end-to-end 10-task packed PACT result, R4 + `SHA256SUMS` check, and explicit `KG-ODC-1/2/3` final verdict + staged path.
