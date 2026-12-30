# Task: CPU-Only Preflight Scaffold & Preregistration for `LPI-421` M3 Stage-2 RTX 3080 Experiment (`Qwen2.5-1.5B` Residual-Stream Mori-Zwanzig 1-Lag + `H64+LUT4`)

You are a CPU-only engineering worker (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`). Do **NOT** touch the GPU, do **NOT** run `lake build` or Lean, and do **NOT** copy any model weights into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

## Source Spec (Read First!)
Read section `## M3 · One deferred RTX 3080 experiment` in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/ASTRA_LPI421_TRACK_B_REPORT.md`
and inspect the exact `H64+LUT4` codec + paired bootstrap/Holm helper in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/`

## Working Directory
Create and put ALL outputs in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/`
Python interpreter: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (already has PyTorch, transformers, numpy, scipy; DO NOT install packages or create venvs!).

## Exact Requirements
1. **Verify Local Frozen Model Snapshot (Metadata & Tokenizer Only, ZERO GPU, ZERO Weight Loading into RAM/VRAM):**
   - Locate local Hugging Face cache snapshot `989aa7980e4cf806f80c7fef2b1adb7bc71aa306` of `Qwen/Qwen2.5-1.5B-Instruct` (check `$HOME/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306`).
   - Verify `config.json` (28 layers, `hidden_size=1536`, 12 query / 2 KV heads, tied embeddings), `model.safetensors` byte size, and load ONLY the tokenizer offline (`local_files_only=True`) to record tokenizer revision & vocab hash.
2. **Build & Freeze the 128-Document Manifest (`manifest_128_docs.json` + SHA-256):**
   - Source 64 distinct English prose documents and 64 distinct code documents from **local public/cached datasets or clean local text/code corpora on disk** (check `$HOME/.cache/huggingface/`, `$HOME/hf-datasets/`, or clean non-secret local public code/docs — NEVER include any secrets, `.env`, `chabi/`, Meta `HOLD_PRIVATE_TOS`, or internal `expedition/scratch` research reports! Prefer cached Hugging Face datasets / local standard library Python files + local cached prose datasets like WikiText/TinyStories/GSM8K/ARC/etc. if present on disk; check what's already cached locally under `$HOME/.cache/huggingface/datasets/` or `$HOME/hf-datasets/` or `$HOME/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/`!).
   - Deduplicate by SHA-256, require every document to yield `>= 257` non-padding tokens under the frozen `Qwen2.5-1.5B-Instruct` tokenizer, sort by SHA-256 within each type (`prose`, `code`), assign first 16 of each type (32 total) to `calibration` and remaining 48 of each type (96 total) to `test`, store exact 257-token IDs (or deterministic slice spec + SHA-256 of token IDs) in `manifest_128_docs.json` with 0 cross-document windows and 0 train/test overlap!
3. **Implement Complete GPU Runner (`run_m3_stage2_qwen.py`) + Exact Codec & Stats Module (`m3_codec_and_stats.py`):**
   - Must support:
     - `--preflight-cpu`: runs full end-to-end verification on CPU using a tiny deterministic synthetic 4-block PyTorch residual model (width 1536 or parameterized width e.g. 256/1536 with 64-channel groups, `n_groups=24` or `4`, tied head) exercising EVERY code path:
       1. Exact `H64+LUT4` encode/decode bit-parity check against Track B's exact LUT constants & fast Walsh-Hadamard transform (verify byte-budget math: 2 packed slots of `23 x 36 = 828 B` -> `1,656 B/token`, `423,936 B/window`, matching 8-bit single-slot `23 x 68 = 1,564 B/token`, plus explicit transient buffer accounting).
       2. Exact `P` (keep 23 of 24 64-ch groups, drop lowest calibration mean-energy group at entry to block 20, tie-break lowest index) and `Q = I - P`.
       3. All arms & diagnostics:
          - `teacher` (uncompressed),
          - `proj_only` (projection `P` only),
          - `h64_only` (H64 quantization only, no drop),
          - `mz1_h64_lut4` (test arm: Markov on block 20, then `u_i = Q F_{i-1}(y_{i-1})`, `y_{i+1} = decode(encode(P F_i(y_i + u_i)))` for blocks 21..23, transiently recomputed from preceding compressed input, feeding `y_24` into blocks 24..27),
          - **Control 1 (`markov_h64_lut4`):** identical `P` + H64 LUT4 Markov (`y_{i+1} = decode(encode(P F_i(y_i)))`),
          - **Control 2 (`scalar_gain_h64_lut4`):** calibrated per-block scalar gain on Markov,
          - **Control 3 (`shuffled_lag_422`):** identical 1-lag structure with previous channels shuffled by fixed permutation seed `422`,
          - **Control 4 (`current_ridge_64x64`):** current-only `64 x 64` ridge correction per retained group fitted on projected teacher next-state residuals at calibration (with fixed CV/regularization specified in prereg),
          - **Control 5 (`single_slot_8bit_h64_gain`):** single-slot 8-bit H64 uniform + calibrated scalar gain (`23 x 68 B/token`).
       4. Exact calibration-time `Q` fast-memory directional diagnostic: `RMS(Q[F_i(y_i + u_i) - F_i(y_i)]) / RMS(u_i)` per non-initial block (record & flag if `> 0.2` or denom `== 0`).
       5. Exact chunked-logit forward KL (`teacher || arm`, FP32 reductions, memory-safe chunks `< 8 GiB`), next-token NLL, projected MSE, paired document bootstrap (`B=10000` fixed seed), one-sided Holm sign test across all 5 contrasts, and exact prospective decision logic (`PROMOTE` vs `STOP_KILL_GATE_TRIPPED` per Track B §M3 thresholds: `>= 5%` lower mean KL vs EACH of 5 controls, bootstrap upper ratio `< 1`, Holm sign `p <= 0.05`, upper 95% NLL increase `<= 0.005 nats/tok`, 0 nonfinites, `<= 20%` median prefill time overhead vs compressed Markov).
       6. Strict GPU safety inside `--run-gpu` mode (NOT invoked in this CPU task!): `torch.cuda.set_per_process_memory_fraction` / explicit `5.5 GiB` peak abort guard, `torch.cuda.init()` before `reset_peak_memory_stats()`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `use_cache=False`, `torch.no_grad()`, atomic JSON receipt flush (`STAGE2_M3_VERDICT.json`) before teardown, NVML power/energy logging (`nvml_avg_power_w`, `energy_j_per_tok`), and explicit `memory_allocated() == 0` cleanup!
     - `--dry-run`: prints exact frozen config, manifest SHA-256, byte budgets, and arm list with zero model loading.
4. **Write Frozen Preregistration (`PREREG_M3_STAGE2.md`) + `SHA256SUMS`:**
   - Freeze all hyperparameters, seeds, ridge lambda grid, byte-budget accounting, and prospective kill gates BEFORE any GPU touch.
   - Generate `SHA256SUMS` covering all scripts, `manifest_128_docs.json`, and `PREREG_M3_STAGE2.md`, and verify `sha256sum -c SHA256SUMS` == 100% OK.
5. **Mandatory R4 3/3 CPU Verification:**
   - Run `run_m3_stage2_qwen.py --preflight-cpu` and `--dry-run` under ALL THREE R4 modes with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`:
     - `-I -B`
     - `-I -O -B`
     - `-I -B -W error`
   - Verify byte-identical deterministic JSON/stdout outputs across all 3 modes (0 bare `assert`s, 0 warnings, 0 `__pycache__`).
   - Also run a quick `m3_codec_and_stats.py` parity test proving bit-for-bit agreement with Track B's `H64+LUT4` implementation!

## Required Output Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/SOL_M3_STAGE2_PREFLIGHT_REPORT.md` starting with:
`# STATUS: READY_FOR_STAGE2_GPU` (or `# STATUS: BLOCKED` with exact cause)
Include:
- Verified snapshot path + config + `model.safetensors` byte size,
- Manifest summary (64 prose + 64 code sources, 0 overlap, 32 cal / 96 test, exact `manifest_128_docs.json` SHA-256),
- Exact `H64+LUT4` parity verification against Track B,
- Exact R4 3/3 preflight hashes (`-I -B`, `-I -O -B`, `-I -B -W error`) and `sha256sum -c SHA256SUMS` count,
- Exact 1-line `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle ...` command ready for our next idle RTX 3080 GPU slot!
