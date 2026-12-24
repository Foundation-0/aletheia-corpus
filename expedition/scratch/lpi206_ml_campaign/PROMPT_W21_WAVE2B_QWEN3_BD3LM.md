# Task: Wave 2B — Controlled Block-Diffusion (`BD3-LM`) Scientific A/B, `H128` Reversal Replication, `PACT` + `M`-Tiled AVX-512 C++20 Stage (`dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1`)

## Objective
Run a rigorous, preregistered CPU-only controlled scientific experiment on **`dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1`** (pinned commit `60f77bba67ba94231c16f5fb29bc66c500b038f1`, Apache-2.0, `0.752B` / `1.503 GB` BF16) to test three scientific hypotheses AND determine honestly whether it passes all 3 strict kill gates for a public Hugging Face release (`ahrazzle/qwen3-0.6B-bd3lm-pact-q4-mlabs`):

1. **Controlled `MDLM` vs `BD3-LM` Outlier & Value-Brake Physics (A/B vs Wave 1B-2 `Qwen3-0.6B-diffusion-mdlm-v0.1`):**
   - Measure per-layer SwiGLU `down_proj` top-1% energy concentration, RMS spike ratio, and single-layer W4 G32 KL sensitivity across all 28 layers (`0..27`) of `Qwen3-0.6B-diffusion-bd3lm-v0.1`.
   - Compare directly against our verified Wave 1B-2 findings on `Qwen3-0.6B-diffusion-mdlm-v0.1` (Layer 2 `99.995%` / `6,942x` RMS, Layer 27 `88.677%` / `302x` RMS).
2. **Cross-Architecture Replication of the `SOP-25` `H128` Reversal Discovery:**
   - Select the top sensitive Value-Brake layers (auto-selected by measured per-layer W4 KL sensitivity, keeping total protected INT8 layer count `<= 10` so compressed weights remain `<= 590 MB`, i.e., `>= 2.55x` smaller than `1.503 GB` BF16).
   - Compare at **EXACTLY matched byte budgets**:
     - `PCWSC-VB`: top-`k` sensitive layers in W8 G128 + remaining linear layers in Hessian-regularized `PC-WSC` (`H_a = H + 0.15 * mean(diag(H)) * I`) GPTQ W4 G32.
     - `H128-PCWSC-VB`: identical layer split & byte budget with orthogonal Hadamard-128 input/column rotation before W4 G32 quantization.
     - `RandProt-Q4`: byte-matched control protecting `k` uniformly random layers (fixed seed) with naive RTN W4 G32 on the rest.
   - Evaluate exact logit KL divergence vs FP32 across 3 masking levels (`20%`, `50%`, `80%`) on fixed held-out text+code calibration/eval probes (separate calibration vs eval sets — zero leakage!).
3. **Block-Diffusion `PACT` Parallel Decoding + `M`-Tiled AVX-512 C++20 Kernel:**
   - Adapt our verified `M`-tiled AVX-512 C++20 GEMM kernel from `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/kernel.cpp` (read it first! Do NOT copy weights into `expedition/`!) for `Qwen3-0.6B-bd3lm` (note Qwen3 `head_dim`, `q_norm`/`k_norm`, GQA `num_key_value_heads`, and block-diffusion attention mask!).
   - Benchmark matched 4-thread CPU latency (`OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`, `TORCH_NUM_THREADS=4`) and peak RSS of:
     - Packed `M`-tiled AVX-512 C++20 forward vs matched Native FP32 vs matched Native BF16, plus KL vs expanded dequantized weights (`64/64` top-1 token match check).
   - Benchmark end-to-end block-diffusion generation on a 10-prompt suite (5 executable Python coding tasks + 5 exact-checked factual/reasoning prompts):
     - FP32 stock block decoding (1 token/step inside each block, with prefix KV cache if supported by upstream `bd3lm` architecture; inspect upstream modeling code / config carefully so attention masking is 100% faithful to `bd3lm-v0.1`!).
     - Packed `PCWSC-VB` + `PACT` (entropy/margin-gated parallel token commit per block, reporting NFE, real wall seconds, executable Python pass@1, factual exact match, distinct-2 diversity `D2`, and pad rate).
     - Controls: `RandProt-Q4` + `PACT`, and `PCWSC-VB` + `A1-Random` (same step/commit budget with random position commit order).

## Pre-Registered Kill Gates (Strict Law 4 — Report Honestly, Zero Threshold Hacking!)
- **`KG-BD3-1` (Quantization Quality & Compression):**
  - `PCWSC-VB` packed binary size `<= 590 MB` (`>= 2.55x` smaller than `1.503 GB` upstream BF16).
  - Held-out KL vs FP32: `< 0.025` at 20% and 50% masking, AND `< 0.030` at 80% masking.
  - Beats byte-matched `RandProt-Q4` by `>= 3.0x` at 50% masking.
- **`KG-BD3-2` (Parallel Decoding Speedup & Quality):**
  - `PCWSC-VB + PACT` achieves `>= 1.80x` real wall speedup over FP32 stock 1-token/step block baseline.
  - Matches or exceeds FP32 stock score on the 10-prompt exact-checked suite AND preserves `D2 >= 0.95 * D2_stock` with pad rate `< 5%`.
- **`KG-BD3-3` (Packed C++20 Kernel Speed, Memory & Parity):**
  - Single-pass `M`-tiled AVX-512 packed forward is `>= 1.25x` faster than matched Native FP32 on 4 threads.
  - Peak RSS reduced by `>= 55%` vs Native FP32.
  - KL vs expanded dequantized weights `< 1e-6` with `64/64` top-1 match and bit-identical generation parity.

## Mandatory Operational & Safety Rules
1. **Python / Environment:** ALWAYS use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. (GPU0 is in `GPU_NEEDS_RESET`; CPU-only!)
2. **Host Guard (`K-06`):** Wrap heavy PyTorch quantization/benchmark scripts with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 900 -- ...`
3. **ZERO Weights in `expedition/` (`WEIGHTS=0`):**
   - Cache HF downloads in standard `$HOME/.cache/huggingface/` (or `/tmp/hf_bd3lm_work` — clean up temp files after).
   - Write all scripts & logs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/wave2b_bd3lm/`.
   - **ONLY if ALL 3 kill gates (`3/3`) PASS**, stage the release artifacts (packed `.safetensors`, `kernel.cpp`, `build_kernel.sh`, `run_qwen3_bd3lm.py`, `BENCHMARK_RECEIPT.json`, `NOTICE_UPSTREAM_LICENSE.txt`, tokenizer/config files, `SHA256SUMS`) under `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6B-bd3lm-pact-q4-mlabs/` and verify R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) + AVX-512 & portable OpenMP test passes + `sha256sum -c SHA256SUMS`!
   - If `< 3/3` kill gates pass, do NOT stage for HF release; mark clearly `WITHHELD (PARTIAL/FRAGILE)` with exact numbers and root-cause analysis.
4. **Zero Bare `assert`s (`R4`):** Never use bare `assert` in any Python script; raise explicit `RuntimeError`/`ValueError` checks.
5. **Compute & Record Preregistration SHA-256:** Hash this prompt file (`sha256sum`) at the top of your report.
6. **Inspect Reference Files First:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_WAVE2A_AVX512_STAGE.md`
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/kernel.cpp`
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/run_open_dcoder.py`

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_WAVE2B_QWEN3_BD3LM.md` (zero em dashes!) containing:
1. Preregistration SHA-256 + pinned upstream commit (`60f77bba67ba94231c16f5fb29bc66c500b038f1`) + exact `KG-BD3-1/2/3` PASS/FAIL table (`x/3`).
2. Direct `MDLM` vs `BD3-LM` Layer 0–27 outlier/Value-Brake comparison table.
3. Exact `PCWSC-VB` vs `H128-PCWSC-VB` vs `RandProt-Q4` byte-matched KL table (`20% / 50% / 80%`) and verdict on whether the `H128` reversal replicates!
4. `PACT` vs Stock vs `RandProt-Q4` vs `A1-Random` end-to-end 10-prompt wall-time, NFE, Python/factual accuracy, `D2`, and pad rate table.
5. `M`-tiled AVX-512 C++20 vs Native FP32 vs Native BF16 latency, RSS, KL parity, and staging/R4 verification status.
