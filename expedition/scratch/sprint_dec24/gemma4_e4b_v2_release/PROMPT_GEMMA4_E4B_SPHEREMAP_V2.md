You are a frontier quantization & CUDA/Triton runtime engineer running on a Linux laptop with an NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM) and 31 GiB system RAM (`HF_HUB_OFFLINE=1`).

### Goal
Build, fuse (activation-Hadamard `IH-4` Triton GEMV), RTX-3080-benchmark, and stage **`Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`** (text-only weights from cached `google/gemma-4-E4B-it`, `Apache-2.0`) under:
`$HOME/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/`

AND run the preregistered 4th-family out-of-sample replication (`EXP-3`) of our coordinate-basis quantization-cliff predictor across all 42 `down_proj` matrices of `Gemma-4-E4B-it`!

### Existing Reference Patterns (Read First — Do NOT Reinvent!)
- Proven fused `IH-4` Triton runtime & builder from our `Qwen3.5-9B` release (`20.173 tok/s` resident on this exact RTX 3080):
  - `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/qwen35_spheremap.py`
  - `$HOME/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/` (inspect builder/eval/predictor scripts there!)
- Cached source checkpoint (`HF_HUB_OFFLINE=1`):
  - `$HOME/.cache/huggingface/hub/models--google--gemma-4-E4B-it/snapshots/4ecc2ba63bcac23ba4a767fc87025b1450f84c9c/`
- Python GPU venv: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`
- Host resource guard: `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- ...`

### Architectural Requirements for `Gemma-4-E4B-it`
1. **Inspect exact installed `transformers` `Gemma4ForConditionalGeneration` / `Gemma4TextModel` implementation first** so EVERY architectural detail matches upstream `transformers` exactly (KV-shared layers if present, sliding vs full attention, `layer_scalar`, softcapping if any, `tie_word_embeddings=True`, `per_layer_model_projection`, `per_layer_input_gate`, `per_layer_projection`, `embed_tokens_per_layer` scaling & gating!).
2. **Text-only scope & memory layout for 8 GiB VRAM:**
   - Exclude `vision_tower.*` and `audio_tower.*` (cleanly document text-only scope; strip or keep `config.json` valid for text generation with `architectures` and `model_type` so HF `trackDownloads: true` works!).
   - **`model.language_model.embed_tokens_per_layer` (`2,818,572,288` params = `5.64 GB` in BF16!):** Quantize row-wise to `W8` (`int8` + `fp16` per-row scale = ~`2.82 GB` on disk / CPU pinned RAM!) and keep it on CPU for O(1) per-token row lookup + `to(cuda)` (`0 MiB` GPU VRAM for the 2.82B PLE table!). Verify its SQNR and parity vs BF16 PLE!
   - **`model.language_model.embed_tokens` (`671,088,640` params, tied with `lm_head`):** Quantize to `W8` (per-row `int8` + `fp16` scale = ~`672 MB` on GPU) with exact fused/fast `lm_head` matvec and token embedding lookup!
   - **All 42-layer language-model linear projections (`q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj`, `per_layer_input_gate`, `per_layer_projection`, `per_layer_model_projection`):** Quantize every linear projection whose `in_features % 64 == 0` with `H_64` Hadamard rotation + `IH-4` (4.25 bpw: 4-bit packed `uint8` + per-64-block FP16 scale, exact `SphereMap-v2` format matching `qwen35_spheremap.py`!). Keep all norms, `layer_scalar`, and any tiny non-64-divisible tensors in source precision.
   - Use our fused activation-Hadamard `IH-4` Triton GEMV kernel (and optional `M=1` CUDA graph replay if clean & verified exact) so single-token decode runs at peak RTX 3080 bandwidth with ZERO intermediate BF16 weight materialization!
3. **Strict Verification & Benchmarks (ALL wrapped in `host_resource_guard.py`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`):**
   - **Kernel parity:** Test all distinct packed Gemma-4 matrix shapes across `M in {1, 2, 5, 17}` (FP32 max abs error, FP32 min cosine, BF16 min cosine). Run `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) with ZERO bare `assert`s!
   - **Head-to-head RTX 3080 benchmark (BF16 baseline vs `IH-4` resident + CPU-PLE `W8`):**
     - Same 5 prompts (P1-P5, including executable sieve verification for P3 against trial division for -2..257), same 128-token greedy decode after prefill, same chat PPL / Top-1 / KL corpus (all shifted chat targets), zero NaN/Inf logits, zero triple repeats.
     - For the BF16 baseline (16 GB source > 8 GB VRAM): run with CPU-offloaded PLE + streamed blocks (just like `Qwen3.5-9B` BF16 baseline) so both arms execute cleanly on this exact 8 GiB laptop with zero OOM!
     - Measure 100 Hz NVML (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) with mandatory `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer, plus peak board VRAM (`nvidia-smi`) AND peak allocated VRAM (`torch.cuda.max_memory_allocated`).
     - If any P1-P5 greedy answer differs from BF16, diagnose honestly whether it is 4-bit quantization noise (by checking independent FP32 unpack) vs a kernel bug (fix any kernel bug immediately!).
   - **Preregistered 4th-family `EXP-3` predictor replication (42 `down_proj` layers):**
     - Compute unrotated `LUT4` SQNR vs `H_64 IH-4` SQNR and rotation gain across all 42 `model.language_model.layers.*.mlp.down_proj.weight` matrices.
     - Test the exact 6 predictors (`mean column max/RMS`, `mean row max/RMS`, `excess kurtosis`, `global max/RMS`, `s1/s2`, `s1/median spectrum`) with 2,000 shared permutation shuffles (`seed=20261226`, `+1` correction, two-sided p).
     - Also check orthogonal `H_64` singular-value invariance (`max rel diff` on worst cliff layer).
     - Save full JSON receipt to `$HOME/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/cliff_predictor_receipt.json` (NO internal `exp3` string in the filename!).
4. **Staging Discipline (`WEIGHTS=0` in `expedition/`, NO HF upload yet!):**
   - Stage cleanly under `$HOME/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/`:
     - `model.safetensors`, `config.json`, `generation_config.json`, `tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja`, `gemma4_spheremap.py`, `quant_manifest.json`, `eval_r1_fused_receipt.json` (MUST include `"config.json"`, `"model.safetensors"`, `"gemma4_spheremap.py"` in `file_sha256`!), `cliff_predictor_receipt.json`, `LICENSE` (Apache-2.0), `NOTICE_UPSTREAM_LICENSE.txt`, and sorted `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
   - Leave ZERO `.safetensors`/`.pt`/`.bin` weight files inside `$HOME/Projects/expedition/`.
   - Verify GPU teardown cleanly (`torch.cuda.memory_allocated() == 0`, `nvidia-smi` `< 50 MiB`).

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release/FINDINGS_GEMMA4_E4B_V2.md` (<= 38 lines) containing exact measured tables (BF16 vs `IH-4` tok/s, VRAM, NVML W & J/tok, Chat PPL, Top-1, KL, P1-P5), SQNR distribution (incl. `W8` PLE & `embed_tokens` + `down_proj` raw LUT4 vs `H_64 IH-4`), kernel parity, `EXP-3` 6-predictor table, GPU cleanup proof, and exact `model.safetensors` + `gemma4_spheremap.py` SHA-256s.
