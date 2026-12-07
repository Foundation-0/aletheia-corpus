You are a senior quantization & CUDA systems engineer executing **EXP-Q121 Stage A1 — Phase 2 (Live RTX 3080 8 GiB Streaming Quantization & 4-Arm Benchmark on `Qwen/Qwen3.5-9B`, Track S253)**.

CONTEXT FROM PHASE 1 (ALREADY DONE ON DISK):
- `$HOME/Projects/expedition/track-s253-flagship-scaleup-qwen-gemma/quant_stream_qwen35_9b.py` and `test_quant_stream_qwen35_9b.py` are ALREADY written and passed `117/117` `3x -I` + `15/15` `torch-selftest`.
- `Qwen/Qwen3.5-9B` (`c202236235762e1c871ad0ccb60c8ee5ba337b9a`, `19.31 GB`) is ALREADY downloaded in `$HF_HOME/hub`! Run ALL Python/PyTorch/HF execution strictly OFFLINE (`HF_HUB_OFFLINE=1`) — ZERO network downloads!
- Phase 1 uncovered a real architectural finding: keeping `embed_tokens` + `lm_head` (248K vocab) in BF16 costs `3.8028 GiB`, pushing `A_ref4` (`4.0 bpw`) to `7.2227 GiB > 7.2 GiB`.

STRICT RULES:
- Work strictly as ONE non-Claude agent (`qwen4-max`). Do NOT spawn subagents. ZERO Claude involvement.
- Use `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for torch/CUDA runs, and `python3 -I -B` / `-I -O -B` / `-I -B -W error` for pure-CPU tests (`0` bare asserts).
- **HOST SAFETY (`K-06` — NEVER BYPASS):** Every GPU/PyTorch model run MUST execute under:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- <cmd>`
- **WEIGHTS HYGIENE (`SOP-13`):** Keep **`WEIGHTS=0`** inside `$HOME/Projects/expedition/`! Stage the final winning quantized checkpoint + `SHA256SUMS` ONLY under `$HOME/hf-releases/SiliQwen-3.5-9B-stageA/`.
- **DISPLAY SAFETY:** Do NOT touch display power/brightness (`eDP-1` stays disabled, `DP-3` stays readable).

TASKS:
1. **Upgrade `quant_stream_qwen35_9b.py` for Groupwise `Q8_0` (`G=64`) `embed_tokens` + `lm_head` Compression (Reclaiming ~1.85 GiB VRAM!):**
   - Add symmetric per-group (`G=64`) `int8` (`Q8_0` + FP16 scales) quantization for `embed_tokens` and `lm_head` (keeping RMSNorms, conv1d, Gated-DeltaNet scalar/decay gates in BF16/FP32).
   - Verify exact static byte math: BOTH `A_ref4` (`4.0 bpw` + `Q8` embed/head) AND `A0`/`A1`/`A2` (`3.0 bpw` + `Q8` embed/head) now fit comfortably under `7.2 GiB` (`~5.4 GiB` and `~4.6 GiB`!) leaving generous KV-cache & activation headroom on RTX 3080!
   - Also check `test_quant_stream_qwen35_9b.py` and add unit tests for `Q8_0` `embed`/`lm_head` roundtrip accuracy (SQNR `>= 38 dB` on Gaussian mock embeddings) and exact byte accounting.
   - Re-verify **`3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`)** + **`torch-selftest`** (`0` failures, `0` bare asserts!).
2. **Wait Cleanly for `MemAvailable >= 12.0 GiB` (No Guard Bypass!):**
   - At launch, 2 tiny sibling workers (`Wave-35` and `Aletheion PR`) were still finishing (~0.6 GiB RAM combined, `MemAvailable=11.3 GiB`).
   - Poll `/proc/meminfo` cleanly every 20s (up to 480s max) until `MemAvailable >= 12.1 GiB` and `nvidia-smi` memory `< 300 MiB`.
   - If `MemAvailable` still fails to reach `12.0 GiB` after 480s, FAIL CLOSED cleanly (`DEFERRED_RAM_GUARD_AGY_RSS`), reporting exact `MemAvailable` and top 3 RSS processes — NEVER bypass `--min-mem-gib 12`!
3. **1-Pass Live RTX 3080 GPU Execution (Wrapped in `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle`):**
   - Step 3a: Run **1-layer GPU dry-smoke** (`torch.cuda.set_device(0); _ = torch.empty((1,), device="cuda:0"); del _; torch.cuda.reset_peak_memory_stats(0)`), asserting `torch.cuda.memory_allocated() == 0` on teardown!
   - Step 3b: Run full offline **`Qwen/Qwen3.5-9B`** streaming quantization + live RTX 3080 evaluation across all 4 preregistered arms:
     - **`A_ref4`** (`4.0 bpw` Block-Hadamard `G=64` + `Q8` embed/head)
     - **`A0`** (`3.0 bpw` uniform Block-Hadamard `G=64` + `Q8` embed/head)
     - **`A1`** (`A0` + **`S251` zero-bit SwiGLU `(P, S)` cortical folding** calibrated on `cal` split ONLY, `+0.000 bpw`, `+0 ns` runtime — log exact FP32 `(P, S)` identity drift `< 1e-5` & `down_proj` crest factor reduction!)
     - **`A2`** (**LAMQ-inspired Fisher/activation-sensitivity mixed-bit allocation** byte-matched to `A0` within `<= 0.01 bpw`, calibrated on `cal` split ONLY!)
   - Evaluate strictly on zero-overlap held-out WikiText-2-raw `test` split (assert `0` val/test overlap!), measuring:
     - Exact packed weight + metadata GiB, effective bpw
     - Peak RTX 3080 VRAM MiB (assert `<= 7,372 MiB` = `7.2 GiB`!) + `memory_allocated() == 0` teardown + `nvidia-smi < 50 MiB`
     - Real NVML telemetry (`Lock` + `not thread.is_alive()` before `nvmlShutdown()`): `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`
     - Prefill & decode `tok/s`
     - Held-out `test` NLL & PPL + paired token-NLL delta & 95% bootstrap CI (`A1 vs A0`, `A2 vs A0`, `A0 vs A_ref4`)
     - 3 deterministic greedy text generations (`max_new_tokens=64`) verifying real-world coherence!
4. **Stage Winning Quantized Checkpoint & Update Verdicts:**
   - If `KG-1..KG-4` pass (or `PARTIAL`), save the best `3.0 bpw` (or `4.0 bpw` if dramatically better) quantized checkpoint + `manifest.json` + `SHA256SUMS` under `$HOME/hf-releases/SiliQwen-3.5-9B-stageA/` (`WEIGHTS=0` in `expedition/`!).
   - Update `$HOME/Projects/expedition/track-s253-flagship-scaleup-qwen-gemma/STAGE_A1_VERDICT.json` and `STAGE_A1_REPORT.md` with ALL live measured numbers (0 invented fields, honest `PASS`/`PARTIAL`/`FALSIFIED` per gate!).
   - Write a strictly bounded `<=15`-line receipt to `$HOME/Projects/expedition/scratch/EXP_Q121_STAGE_A1_PHASE2_RECEIPT.md` with exact numbers (packed GiB, peak VRAM MiB, PPL for `A_ref4`/`A0`/`A1`/`A2`, paired CIs, decode tok/s, NVML J/tok, Kill-Gate verdicts, staged release path + SHA-256).

Print ONLY that <=15-line receipt on exit.
