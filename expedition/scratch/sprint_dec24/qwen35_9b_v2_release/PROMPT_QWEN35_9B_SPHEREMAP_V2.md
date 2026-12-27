Build, fuse, and rigorously verify **`Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4`** on this RTX 3080 (`8 GiB` VRAM) laptop, staging ALL weight/checkpoint artifacts strictly outside `expedition/` under:
`$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/`
(Work/logs/scripts directory: `$HOME/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/`, strictly `WEIGHTS=0` inside `expedition/`!)

### Ground-Truth Local Inputs (ALL ALREADY CACHED OFFLINE — use `HF_HUB_OFFLINE=1`!)
- Upstream base model (`Apache-2.0`): `$HOME/.cache/huggingface/hub/models--Qwen--Qwen3.5-9B/snapshots/*`
- Prior ancestry anchor (`LPI-61` head-to-head comparison): `$HOME/.cache/huggingface/hub/models--ahrazzle--Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs/snapshots/*`
- Proven `4.05x` fused activation-Hadamard Triton `IH-4` GEMV reference implementation: `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/nanbeige_spheremap.py`

### Strict Engineering & Host-Guard Rules
- Python venv: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- Wrap EVERY GPU step via `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- ...`, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` after every GPU exit, and log `100 Hz` NVML telemetry tagged `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`.
- Zero bare `assert`s in runtime/eval code; 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) parity on runtime/analysis scripts; zero `/home/` paths in staged deliverables; zero internal expedition IDs in staged files.

### Execution Plan
1. **Architecture & Budget Inspection (CPU-first, `CUDA_VISIBLE_DEVICES=""`):**
   - Inspect `Qwen/Qwen3.5-9B`'s exact `config.json` and safetensors weight inventory (32 layers, Hybrid `3:1` Gated DeltaNet `linear_attn` + full attention `self_attn`, MLP projections, `embed_tokens`, `lm_head`, norms, `conv1d`, `A_log`, `dt_bias`).
   - Identify ALL large 2D linear projections suitable for `H_64`-rotated `TFP6` `IH-4` (`64`-element blocks, checking divisibility by 64!) vs sensitive small/1D/recurrent-state/embedding/head tensors kept in clean BF16 (or W8 if needed so total resident GPU VRAM during `M=1` decode stays comfortably **`<= 6.5 GiB`** inside `8 GiB` RTX 3080 with room for KV/GDN state + activations!).
   - **Preregistered `EXP-2` Out-of-Sample Cliff Predictor Test (BEFORE rotation!):** On all `32` `down_proj` matrices of `Qwen/Qwen3.5-9B` (completely unseen architecture relative to `Spark`/`Nanbeige`!), compute BOTH unrotated `LUT4` SQNR AND `H_64`-rotated `IH-4` SQNR, AND test our `EXP-1` post-hoc discovery (`col max/rms MEAN`, `row max/rms MEAN`, `kurtosis`, `max/rms`) head-to-head against spectral `BBP s1/s2` and `s1/bulk` via exact float64 Spearman $\rho$ + 2,000-shuffle seeded permutation p-values! Save to `exp2_qwen35_cliff_predictor.json`.
2. **Quantize & Export Tier 2 `IH-4` Checkpoint (Streaming CPU/GPU, Peak VRAM `< 4 GiB`):**
   - Quantize layer-by-layer (streaming from safetensors shards so RAM stays low!) into `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/model.safetensors` (plus `quant_manifest.json`, upstream `config.json`, `generation_config.json`, tokenizer files, `LICENSE`, and `NOTICE_UPSTREAM_LICENSE.txt` preserving `Apache-2.0` + upstream `Qwen/Qwen3.5-9B` attribution).
   - Compute exact `model.safetensors` SHA-256 and per-matrix SQNR distribution (`min/median/mean/max` dB across all quantized matrices, explicitly comparing `down_proj` unrotated vs `H_64`-rotated!).
3. **Fused Activation-Hadamard Triton `IH-4` Runtime (`qwen35_spheremap.py`):**
   - Adapt the proven `4.05x` activation-side Hadamard Triton `IH-4` GEMV ($(x H_{64}) W_{\text{rot}}^\top$, register-fused, ZERO dense BF16 weight materialization to HBM!) for `Qwen3.5-9B`'s exact shapes (including `M=1` decode + `M>1` prefill path, CUDA Graph safe if applicable, and Metal-compatible weight layout!).
   - Verify exact FP32 kernel parity (`max_abs_err < 1e-4`, `min_cos > 0.999999`) AND BF16 cosine parity (`min_cos > 0.9999`) across every distinct projection shape of `Qwen3.5-9B` (do NOT fail on naive 1-local-ULP near-zero cancellation!).
4. **End-to-End RTX 3080 Benchmark & Ancestry Comparison (`eval_r1_fused_receipt.json`):**
   - Measure full end-to-end `M=1` 128-token decode on RTX 3080 (with live `100 Hz` NVML telemetry, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`):
     * **`Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4`** (fully resident on RTX 3080!): `tok/s`, `J/tok`, `W`, `peak VRAM MiB` (target `<= 6.5 GiB`), `post-exit VRAM < 50 MiB`.
     * **Head-to-head Reference 1 (Upstream BF16 streaming / layer-offload baseline):** teacher-forced held-out chat/eval corpus PPL, Top-1 agreement, KL divergence, `NaN=0, Inf=0`, `0` triple repeats, AND exact parity on 5 concrete deterministic prompts (`P1`–`P5`, including executable Python prime-sieve verification & math/reasoning checks!).
     * **Head-to-head Reference 2 (`LPI-61` Ancestry Anchor `ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs`):** inspect its metadata/receipt/size/bpw and if runnable cleanly on this RTX 3080 within budget, compare directly on the exact same corpus & `M=1` decode speed/VRAM/PPL! (If its format requires a separate loader or exceeds budget, log its exact published/manifest metrics honestly and compare file size, bpw, and SQNR!)
   - Ensure `eval_r1_fused_receipt.json["file_sha256"]` includes `"config.json"`, `"model.safetensors"`, and `"qwen35_spheremap.py"`!
   - Verify `model.safetensors` SHA-256 unchanged after eval, `WEIGHTS=0` in `expedition/`, and `nvidia-smi < 50 MiB`.
5. **Deliverable:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/FINDINGS_QWEN35_9B_V2.md` (`<=35` lines) with exact tables (`tok/s`, `J/tok`, VRAM, bpw, SQNR, chat PPL, Top-1, KL, `P1`–`P5` pass rate, FP32 kernel parity, `LPI-61` ancestry delta, `EXP-2` Spearman $\rho$ & permutation p-values, and `model.safetensors` + `qwen35_spheremap.py` SHA-256s).
   - Do NOT upload to Hugging Face yet — leave ready for `apros` model card staging + cross-family blinded audit!
