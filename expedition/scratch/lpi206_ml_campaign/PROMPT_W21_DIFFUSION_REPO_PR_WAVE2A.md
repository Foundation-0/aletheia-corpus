# Task: Capture Wave 1B-2 + Wave 2A Code, Benchmarks, `H128` Reversal, & `SOP-27` Why-Peel into `Moissanite-Labs/diffusion` PR (+ Breakthrough Tracker)

## Objective
Open a clean, self-contained PR on **`Moissanite-Labs/diffusion`** (zero model weights, `WEIGHTS=0`!) capturing all verified code, tests, benchmark receipts, negative findings, and theoretical identities produced since PR #4, while preserving ALL existing image/video diffusion work intact (`LPI-238`).

## Primary Source Artifacts to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE2A_OPEN_DCODER.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_WAVE2A_AVX512_STAGE.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_OPEN_DCODER_PUBLISHED.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md`
6. `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/{kernel.cpp,build_kernel.sh,run_open_dcoder.py,BENCHMARK_RECEIPT.json}`
7. Also inspect any verification/test scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` for Wave 2A AVX-512 (`104` matrix tests) so unit tests are bundled and runnable!

## Repository Setup & Branching Rules
1. Clone or update a clean local checkout of `Moissanite-Labs/diffusion` in `/tmp/diffusion_pr_wave2a` (do NOT modify unrelated worktrees).
2. Inspect `git branch -a`, `gh pr list -R Moissanite-Labs/diffusion --state open`, and `gh issue list -R Moissanite-Labs/diffusion --state open` first to understand the directory layout and open Breakthrough Tracker issue (if any).
3. Create a fresh branch off `main` named `feat/dllm-pcwsc-pact-avx512-and-h128-reversal`.
4. Set git author/committer:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
5. Do NOT touch or delete any existing image/video diffusion code or docs. Place the new masked-diffusion LLM runtime, quantization/PACT benchmark receipts, `H128` reversal analysis, and Why-Peel exact identities in a clean modular subdirectory (e.g., `dllm/` or matching repo conventions).

## What Must Be Included in the PR
1. **`M`-Tiled AVX-512 + Portable C++20 GEMM Kernel (`kernel.cpp`, `build_kernel.sh`)** + standalone C++20 unit test suite (running both AVX-512 and portable OpenMP builds cleanly with `rc=0`).
2. **`run_open_dcoder.py`** (R4 clean: passes `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` syntax/import/CLI tests, `0` bare `assert`s).
3. **Structured Receipts & Analysis Markdown:**
   - `BENCHMARK_RECEIPT.json` for `open-dcoder-0.5B-pact-q4-mlabs` (linking the live HF release `https://huggingface.co/ahrazzle/open-dcoder-0.5B-pact-q4-mlabs` at commit `11b3a65870ef834c873fca06fa409ffe4d885215` and the public HF collection `https://huggingface.co/collections/ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`).
   - Honest negative / falsified results documented with equal rigor:
     - `Qwen3-0.6B-diffusion-mdlm-v0.1` (`PARTIAL/FRAGILE`, withheld from HF: missed `< 0.030` KL at 80% masking by `0.0048` nats despite `5.910x`/`2.643x` win over `RandProt-Q4` and confirming Layer 2 `99.995%` / `6,942x` RMS SwiGLU spike).
     - **`H128` Reversal:** Hadamard-128 rotation degraded KL `2.31x / 2.90x / 1.87x` on `open-dcoder-0.5B` under empirical-Gram `PC-WSC` once the 11 sensitive Value-Brake layers were protected in INT8, because 128-channel mixing smears energy across four 32-element quantization groups.
   - The **9 exact algebraic bedrock identities** (RMSNorm Jacobian split, chord shrinkage `sin^2(theta/2)`, KKT Cauchy-Schwarz allocation, suffix telescoping bound, PC-WSC spectral shift, orthogonal invariance, homogeneous gauge transport, absorbing monotonicity, factorized entropy total-correlation gap) + open boundaries, cleanly formatted as math/engineering reference notes for Paper 3 v2.
4. **Hard Hygiene Checks Before Push:**
   - **ZERO model weight files** (`.safetensors`, `.bin`, `.pt`, `.gguf`) — verify `git status` and max file size `< 100 KB`!
   - **ZERO secrets**, **ZERO `[REDACTED_SECRET:unix_home_path]` or `/home/<user>` paths**, **ZERO `sili-` prefixes**, **ZERO internal campaign IDs** (`LPI-*`, `Wave 1*`, `Wave 2*`, `W21`, `KG-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`, `AUDIT-*`), **ZERO em dashes (`—`)**!
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on all markdown files and the PR body until **`0 failure(s), 0 warning(s)`**!
   - Compile & run the C++20 tests (both AVX-512 and portable OpenMP builds) and R4 Python checks (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) directly inside `/tmp/diffusion_pr_wave2a` and record exact exit codes!
5. **Push & Open PR + Breakthrough Tracker Update (`SOP-15`):**
   - Push `feat/dllm-pcwsc-pact-avx512-and-h128-reversal` to `Moissanite-Labs/diffusion` and open the PR via `gh pr create`.
   - Check if `Moissanite-Labs/diffusion` has an open Breakthrough Tracker issue; if yes, post a concise comment summarizing the new live HF model, `104.78x` KL win, `M`-tiled AVX-512 kernel, `H128` reversal, and 9 exact identities (zero em dashes, passes `verify_apros_gate.py --dupes`); if none exists yet, create an open `Breakthrough Tracker` issue with a clean summary of both the image/video bare-metal DSSC track and the text/code dLLM track!
   - Clean up `/tmp/diffusion_pr_wave2a` after confirming the PR URL and commit SHA are live.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_DIFFUSION_PR_WAVE2A.md` (zero em dashes) with:
- Live PR URL, commit SHA, branch name, file list, max file size (`WEIGHTS=0`).
- Live Breakthrough Tracker issue/comment URL.
- Exact test outputs (AVX-512 + OpenMP C++20 tests, R4 Python checks, `verify_apros_gate.py --dupes` `0` failures / `0` warnings).
