You are executing **Wave 2A (`LPI-236` / `open-dcoder-0.5B`)**: braiding Paper 2 (Value-Brake + PC-WSC) + Basalt/SOP-27 (`Hadamard-128` orthogonal block rotation) + Batch E (`PACT` `arXiv:2611.04152v1` zero-training parallel sampler) + real compiled C++20 AVX-512 packed inference on **`fredzzp/open-dcoder-0.5B`** (Apache-2.0, `5,209` 30d downloads, pinned commit `d0d86d5b99960c05258bb1f8265dd91564dbac67`) for our public Hugging Face `Diffusion Models` collection (`ahrazzle/open-dcoder-0.5B-pact-q4-mlabs`).

CRITICAL RULES:
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` (GPU0 needs reset; CPU-only!).
- Keep `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. Put ALL weights, scratch runs, kernels, and staging strictly under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp/` (and final staged release ONLY if ALL 3 kill gates pass under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/`).
- Do NOT upload to Hugging Face (coordinator handles final `apros` README + `publish_hf_artifact.sh`).
- ZERO bare `assert`s in any script; enforce R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on verification scripts.
- ZERO em dashes (`—`) in your final report.
- Be hyper-efficient with CPU time (total timeout 1800s; reuse/adapt the proven AVX-512 C++20 kernel architecture in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-braid-exp/kernel.cpp`!).

EXECUTION PLAN:
1. **Fetch & Inspect `fredzzp/open-dcoder-0.5B`** (revision `d0d86d5b99960c05258bb1f8265dd91564dbac67`):
   - Download into `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp/model/` (only ~1.26 GB BF16, Apache-2.0).
   - Inspect `config.json`, `generation_utils.py`, mask token ID, exact logit-shift convention (Batch E noted shifted logits in `generation_utils.py` — verify exact forward/sampling code so our sampler matches stock 100%!).
   - Record exact BF16 safetensors byte count, architecture (layers, dims, tied/untied head, SwiGLU dims).

2. **Paper 2 Layer Tomography (`open-dcoder-0.5B`):**
   - Run 2 calibration Python coding prompts (128+ activation positions, 64 masked predictions).
   - For every transformer layer, measure: (a) top-1% SwiGLU channel energy %, (b) max/median RMS ratio, (c) single-layer G32 INT4 KL (millinats) against FP32.
   - Automatically select the top-`K` Value-Brake layers by single-layer KL (choosing `K` so total quantized payload stays `>= 3.0x` smaller than BF16, e.g. `K = 4` or `K = 6` out of `num_hidden_layers`, keeping INT8 on the selected layers + tied/untied head/embed).

3. **4-Way Matched-Byte Quantization Showdown (Testing `SOP-27` Prediction `P1`!):**
   Compare 4 quantized arms (all 3 protected arms MUST have IDENTICAL payload bytes to the exact byte, and `<= 420 MB` / `>= 3.0x` compression vs BF16):
   - `Base-Q4`: G32 symmetric INT4 linear layers + G128 INT8 embed/lm_head.
   - `RandProt-Q4`: byte-matched null protecting `K` random non-VB layers at INT8 (fixed seed).
   - `PCWSC-VB`: protecting the `K` Paper-2 Value-Brake layers at INT8 + PC-WSC ridge (`a = 0.15`) GPTQ on all INT4 layers.
   - **`H128-PCWSC-VB`**: **Exact orthonormal block-128 Walsh-Hadamard transform (`W' = W H_128`, `x' = H_128^T x` via fast $O(d \log 128)$ FWHT!)** applied to every INT4 linear layer (with `in_features % 128 == 0`) BEFORE PC-WSC ridge `0.15` quantization + Paper-2 Value-Brake layers at INT8!
   - Measure paired KL (`FP32 || Q`) at 20%, 50%, and 80% masking across held-out Python coding prompts (disjoint from calibration prompts!).

4. **Sampler Showdown on Real Executable Python Code Tasks (Testing `PACT` `arXiv:2611.04152v1` + `DSSC`!):**
   - Use **10 diverse, deterministic, unit-testable Python coding tasks** (HumanEval/MBPP-style function bodies, 64 to 96 token generation canvas, non-trivial logic — NOT trivial 5-token completions, and report exact pad fraction!).
   - Grade every completion with an actual isolated Python unit-test harness (`pass@1` executable count out of 10), PLUS distinct-2 (`D2`), pad %, NFE (forward passes), and real wall seconds!
   - Arms (first on FP32, then run the winning quantization arm with the winning sampler AND with `Base-Q4` & `RandProt-Q4`!):
     - `Stock`: official `open-dcoder-0.5B` sampler (`steps = 64`, plus `steps = 32` reference).
     - `A1-Random`: matched-NFE random unmasking null.
     - `A2-DSSC`: margin-latching DSSC baseline.
     - **`PACT`**: exact `arXiv:2611.04152v1` draw-then-certify sampler (`x_i ~ p_i^(1/T)`, score `s_i = log p_i(x_i)` untempered, sort descending, certify largest prefix `S` with `prod_{i in S} p_i(x_i) >= tau` — test clean sweep of `tau in {0.4, 0.5, 0.6}`, `T in {0.2, 0.5}` or greedy `T->0` with spacing guard `min_dist` on a tiny dev subset of 2 prompts, lock ONE fixed config before running the full 10-prompt eval!).

5. **Real Compiled C++20 AVX-512 Packed Forward (`kernel.so`) with Fast In-Place FWHT-128:**
   - Adapt `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-braid-exp/kernel.cpp` to add fast fused C++20 in-place block-128 Walsh-Hadamard transform (`H_128 / sqrt(128)`) before the packed INT4 GEMV/GEMM!
   - Compile with `-O3 -march=native -fopenmp -shared -fPIC` into `kernel.so`.
   - Benchmark (median of 5 warm runs, fresh process peak RSS via `/usr/bin/time -v` or `ru_maxrss`, 4 threads on i9-11900H):
     - Native FP32 vs Native BF16 vs Expanded Winning Q4 vs **Packed C++20 AVX-512 Winning Q4**.
   - Verify **bit-exact parity**: KL between Packed C++20 forward and Expanded FP32-dequantized forward `<= 1e-7` and `100%` top-1 agreement!

6. **STRICT PREREGISTERED PUBLISH KILL GATES (Honest Enforcement — Zero Relaxing!):**
   - `KG-ODC-1` (Quant Fidelity): Winning quant arm achieves `>= 3.0x` storage compression vs BF16, beats byte-matched `RandProt-Q4` by `>= 2.0x` on KL at 50% & 80% masking, achieves KL `< 0.030` at ALL THREE mask rates (20%, 50%, 80%), AND matches FP32 executable Python pass rate within `<= 1` problem!
   - `KG-ODC-2` (Sampler Speed & Quality): Winning sampler (`PACT` or `PACT+DSSC`) achieves `>= 1.8x` real wall-clock speedup over `Stock-64` while keeping executable Python pass rate `>= Stock-64` (and strictly beating `A1-Random`), `D2 >= 0.90 * Stock-64`, and pad fraction `< 25%`!
   - `KG-ODC-3` (Native C++20 Value): Packed C++20 AVX-512 forward achieves `<= 1e-7` KL vs expanded, `>= 1.25x` speedup over FP32 (and `>= 2.5x` over BF16), AND `>= 60%` peak RSS reduction vs FP32!
   - **IF AND ONLY IF ALL 3 GATES PASS:** Stage the complete consumer-ready HF artifact under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/` containing: packed `model_q4.safetensors` + metadata/config/tokenizer files, clean standalone `run_open_dcoder.py` (with `--sampler pact|stock` and `--packed`), `kernel.cpp` + `build_kernel.sh`, `NOTICE_UPSTREAM_LICENSE.txt` (Apache-2.0 citing `fredzzp/open-dcoder-0.5B` at `d0d86d5b99960c05258bb1f8265dd91564dbac67`), `BENCHMARK_RECEIPT.json`, and `SHA256SUMS`. Run R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and AST bare-assert check = 0.
   - **IF ANY GATE FAILS:** Do NOT stage final release; write honest failure diagnosis + `SOP-25` exact inversion in the report.

OUTPUT:
Write a dense, zero-fluff report (<= 70 lines, ZERO em dashes) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE2A_OPEN_DCODER.md`
recording exact tables for Paper 2 tomography, 4-way quant KL & byte counts, 10-task Python executable pass rates + NFE + wall speed + D2, packed AVX-512 benchmark, R4 parity, and explicit `KG-ODC-1/2/3` PASS/FAIL verdict.
