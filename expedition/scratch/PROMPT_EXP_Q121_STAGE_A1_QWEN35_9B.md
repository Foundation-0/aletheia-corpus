You are a senior quantization & CUDA systems engineer executing **EXP-Q121 Stage A1 (`Track S253`)**: streaming-layer quantization and real RTX 3080 Laptop (8 GiB VRAM) benchmarking of **`Qwen/Qwen3.5-9B`** (Apache-2.0, ungated, 9.65B params) — replacing our tiny 1.5B `SiliQwen-3.0` flagship with an ambitious, 100% pure-VRAM-resident flagship.

STRICT RULES:
- Work strictly as ONE non-Claude agent (`qwen4-max`). Do NOT spawn subagents. ZERO Claude involvement anywhere.
- Use `PYTHONDONTWRITEBYTECODE=1`. Run pure-CPU tests with `python3 -I -B`, `-I -O -B`, `-I -B -W error` (0 bare `assert`s in production code). Run PyTorch/CUDA/HF code with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- **WEIGHTS HYGIENE (SOP-13):** Download base HF weights ONLY to `$HF_HOME/hub` (default HF cache). Keep **`WEIGHTS=0` inside `$HOME/Projects/expedition/`**! Stage any final quantized checkpoint ONLY under `$HOME/hf-releases/SiliQwen-3.5-9B-stageA/`.
- **HOST SAFETY (`K-06`):** NEVER bypass `host_resource_guard.py`. All GPU/PyTorch model loads MUST run under:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- <cmd>`
  Note: At dispatch time, a user video `ffmpeg` job was using ~6 GiB RAM (`MemAvailable ~5.9 GiB`). Do Phase 1 (code, architecture inspection, `3x -I` CPU selftest, and disk-only `hf download`) FIRST while RAM frees; then poll `MemAvailable` gently (up to 10 min, 20s sleep) until `MemAvailable >= 12.2 GiB` before invoking `host_resource_guard.py`! If `MemAvailable` still stays `< 12 GiB`, **FAIL CLOSED** after Phase 1 + download + `3x -I` PASS and report exact `MemAvailable` cleanly (ZERO OOM risk!).
- **1-PASS GPU DISCIPLINE:** Complete all CPU selftests and 1-layer GPU dry-smoke BEFORE running the full 9.65B streaming pass. Always assert `torch.cuda.memory_allocated() == 0` on teardown, check `nvidia-smi < 50 MiB`, and initialize CUDA context (`_ = torch.empty((1,), device=dev); del _`) before `torch.cuda.reset_peak_memory_stats(dev)`. Always wrap NVML monitoring cleanly with a `Lock` and `not thread.is_alive()` before `nvmlShutdown()`.

PHASE 1 — ARCHITECTURE, REUSE, HARNESS & STREAMING DOWNLOAD (CPU-ONLY, LOW RAM):
1. Create `$HOME/Projects/expedition/track-s253-flagship-scaleup-qwen-gemma/`.
2. Inspect existing local SiliQuant/SiliQwen/S251 implementations (`$HOME/Projects/expedition/track-s251-cortical-folding-quant/bench_stage2b_vanessen_real_llm.py`, existing `SiliQwen-3.0` / `SiliQuant` repos in `$HOME/Projects/expedition/`) AND read `$HOME/Projects/expedition/scratch/WAVE34_PREREG_DRAFT.md` so we follow exact preregistered arms, zero-overlap WikiText-2-raw splitting, and proven Block-Hadamard / `(P, S)` / NVML patterns!
3. Inspect `Qwen/Qwen3.5-9B` exact `config.json` & `model.safetensors.index.json` (and verify exact architecture: hybrid Gated-DeltaNet / linear attention + full attention + SwiGLU MLP + vision tower vs text backbone; verify whether current `transformers` inside `$HOME/.venvs/aletheia-gpu/` natively supports `Qwen3.5-9B`'s `model_type` — if a `transformers` version check is needed, verify BEFORE downloading!).
4. Write `$HOME/Projects/expedition/track-s253-flagship-scaleup-qwen-gemma/quant_stream_qwen35_9b.py`:
   - **Streaming Layer-by-Layer Quantizer:** Opens safetensors shards lazily (`safe_open`) and processes ONE decoder layer at a time on GPU (`< 2 GiB` peak VRAM, `< 3 GiB` peak host RAM!), quantizing linear projections to packed integer payloads + FP16 group scales (`G=64`, Block-Hadamard `H_64`), keeping embeddings, RMSNorms, lm_head, and small router/gate-alpha/conv1d parameters protected (exact byte accounting!). Exclude/note vision tower cleanly if text-only inference flagship (or account for both text-only and full sizes explicitly!).
   - **Preregistered Arms (CS-08 byte-matched across `3.0 bpw` arms!):**
     - `A_ref4`: Streaming `4.0 bpw` Block-Hadamard `G=64` high-precision reference anchor (pure-VRAM <= 5.5 GiB).
     - `A0`: Streaming uniform `3.0 bpw` SiliQuant Block-Hadamard `G=64` baseline.
     - `A1`: `A0` + **`S251` Zero-Bit SwiGLU `(P, S)` Cortical Folding** (`p_coact_sopt_bh` calibrated on `cal` split ONLY, `+0.000 bpw`, `+0 ns` runtime — verify exact FP32 `(P, S)` invariance `< 1e-5` on SwiGLU MLP before quantizing!).
     - `A2`: **LAMQ-inspired Sensitivity-Weighted Mixed-Bit Allocation** byte-matched to `A0` (`<= 0.01 bpw` tolerance: e.g., `4.0 bpw` on top-sensitivity attention / first-2 / last-2 layers and `2.5` or `2.0 bpw` on lowest-sensitivity middle-MLP blocks, selected strictly via activation-weighted squared-error / diagonal Fisher proxy on `cal` split ONLY!).
   - **Strict Integrity & Evaluation:**
     - Zero-overlap WikiText-2-raw `cal` vs `test` splits (purge exact duplicates, assert `0` overlap, reuse offline cached WikiText-2 if available!).
     - Record exact **packed weight bytes**, **metadata bytes**, **effective bpw**, **peak GPU VRAM MiB**, **real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`**, **prefill & decode tok/s**, **held-out test NLL & PPL**, **paired token-NLL delta + 95% bootstrap CI (`A1 vs A0`, `A2 vs A0`)**, **down_proj crest factor**, and **3 deterministic greedy generation coherence samples**!
     - Write `STAGE_A1_VERDICT.json` and `STAGE_A1_REPORT.md` inside `track-s253-flagship-scaleup-qwen-gemma/`, and stage the best passing quantized checkpoint + `SHA256SUMS` under `$HOME/hf-releases/SiliQwen-3.5-9B-stageA/`.
5. Write comprehensive pure-CPU tests (`test_quant_stream_qwen35_9b.py`) and pass **`3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`)** with `0` failures and `0` bare asserts!
6. Download `Qwen/Qwen3.5-9B` cleanly into `$HF_HOME/hub` via `hf download Qwen/Qwen3.5-9B` (verify sha matches `c202236235762e1c871ad0ccb60c8ee5ba337b9a` or record exact resolved commit SHA!).

PHASE 2 — LIVE RTX 3080 STREAMING QUANTIZATION & BENCHMARK (GUARDED):
7. Confirm `MemAvailable >= 12 GiB` and `nvidia-smi < 300 MiB`, run 1-layer GPU dry-smoke under `host_resource_guard.py`, then execute the full `Qwen/Qwen3.5-9B` Stage-A1 benchmark (`A_ref4`, `A0`, `A1`, `A2`) under `host_resource_guard.py` (`HF_HUB_OFFLINE=1` after download!).
8. Evaluate all 4 Kill Gates (`KG-1` VRAM `<= 7.2 GiB` & clean `0 B` teardown, `KG-2` RAM `>= 12 GiB` maintained, `KG-3` coherent generations + strong held-out PPL, `KG-4` honest paired-NLL deltas for `A1`/`A2` vs `A0`) and record verdict (`PROMOTE_TO_PUBLISH_AUDIT` / `PARTIAL` / `FALSIFIED` / `DEFERRED_RAM_GUARD`).
9. Write a strictly bounded `<=15`-line receipt to `$HOME/Projects/expedition/scratch/EXP_Q121_STAGE_A1_RECEIPT.md` with exact numbers (model SHA, packed GiB, effective bpw, peak VRAM MiB, PPL for `A_ref4`/`A0`/`A1`/`A2`, tok/s, NVML J/tok, Kill-Gate verdicts, `3x -I` test counts, artifact paths & SHA-256 prefixes).

Print ONLY that <=15-line receipt on exit.
