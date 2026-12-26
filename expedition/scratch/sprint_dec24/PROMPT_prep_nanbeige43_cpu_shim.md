# Wave-2 Prep: Nanbeige/Nanbeige4.3-3B CPU-Only Compatibility Shim & RTX 3080 Benchmark Harness

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep` (cwd `[REDACTED_SECRET:unix_home_path]/Projects/expedition`).
**CRITICAL RESOURCE RULE: 100% CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)!** Another worker currently holds Exclusive GPU Slot 1. You MUST NOT touch the GPU, MUST NOT run CUDA kernels, MUST NOT run Lean builds, and MUST NOT spend any cloud credits.

## 1. Read Context First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WAVE2_PREP_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/NANBEIGE43_PREP_PLAN.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/STRANDED_AND_LLAMACPP_AUDIT_RECEIPT.md`

## 2. Inspect Local Cache & Upstream `modeling_nanbeige.py`
1. Check what is already cached locally for `Nanbeige/Nanbeige4.3-3B` (and its `Dflash2` drafter if present) under `$HOME/.cache/huggingface/`, `$HOME/hf-releases/`, or `$HOME/models/`. Do NOT download multi-GB weights into `expedition/` (`WEIGHTS=0` in `expedition/`!).
2. Inspect the exact `modeling_nanbeige.py` / `configuration_nanbeige.py` (from local HF cache or minimal metadata/Python file fetch using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` if only `.py`/`.json` files are needed — NO multi-GB safetensors download into `expedition/`!).
3. Identify every incompatibility with installed `transformers 5.24.0` (e.g. removed `transformers.modeling_attn_mask_utils`, `Cache`/`DynamicCache` API changes, `DualLoop` 44-logical-KV-slot indexing across 22 shared layers x 2 passes).

## 3. Build & Verify CPU-Only Shim + Local RTX 3080 Benchmark Harness
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/`:
1. **`nanbeige43_compat_shim.py`**:
   - Clean, minimal, non-monkey-patching-where-avoidable compatibility shim restoring `transformers.modeling_attn_mask_utils` (and any other missing v4 symbols required by `modeling_nanbeige.py`) cleanly for `transformers 5.24.0`.
   - Zero bare `assert`s (explicit `RuntimeError` guards for `-I -O -B` parity).
   - Include a lightweight W4A16/INT4 group-quantized linear helper (pure PyTorch/Triton-compatible or `bitsandbytes`/custom symmetric group-128 INT4 packed weight module — check what quantization libraries are installed in `$HOME/.venvs/aletheia-gpu`!).
2. **`test_nanbeige43_shim_cpu.py`**:
   - Build a tiny synthetic DualLoop Nanbeige config (`hidden_size=128`, `num_hidden_layers=2` x 2 passes = 4 logical KV slots, GQA `8Q/2KV`) and verify on CPU (`CUDA_VISIBLE_DEVICES=""`):
     - `modeling_nanbeige.py` loads cleanly through `nanbeige43_compat_shim.py`,
     - Prefill + multi-step KV-cached decode matches uncached full-sequence forward (`max_abs_err < 1e-4`),
     - Pass-1 vs Pass-2 hidden-state drift / contraction ratio (`||h_pass2 - h_pass1|| / ||h_pass1||`) and exact layer-weight sharing verification work cleanly,
     - Packed W4A16 linear quantizer passes exact round-trip & reconstruction error tests,
     - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) passes with `0` errors and `0` warnings.
3. **`run_nanbeige43_rtx3080.py`** (ready to run as soon as GPU Slot 1 frees up — DO NOT execute on GPU in this task!):
   - Loads `Nanbeige/Nanbeige4.3-3B` from HF cache (staging weights ONLY in `$HOME/.cache/huggingface/` or `/tmp/nanbeige43_stage`, strictly `WEIGHTS=0` in `expedition/`!), quantizes/streams layer-by-layer to W4A16 on CPU/GPU so peak RAM stays well under `12 GiB` and peak VRAM fits inside RTX 3080 `8 GiB` (`<=5.5 GiB` target incl. 8K KV!),
   - Measures: decode `tok/s`, prefill `tok/s`, peak VRAM (`torch.cuda.max_memory_allocated` + NVML), real NVML power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), Pass-1 vs Pass-2 internal contraction & `Q1.15` `R_stick` sensitivity probe, 8K passkey / coherence sanity check, and strict `0 B` PyTorch / `<50 MiB` NVML teardown!
   - Writes `NANBEIGE43_RTX3080_VERDICT.json` and `<=35L` receipt `NANBEIGE43_RTX3080_RECEIPT.md`.
   - Syntax-check & `--dry-run` on CPU (`3x -I`, `CUDA_VISIBLE_DEVICES=""`) so it is 100% ready for one-shot GPU execution.

## 4. Receipt
Write a concise `<=30L` receipt at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANBEIGE43_CPU_PREP_RECEIPT.md`
covering: local cache status (exact weight size/missing files), exact `transformers 5.24.0` shims implemented, installed quant libs in `aletheia-gpu`, `3x -I` CPU synthetic test results, peak RAM estimate for layer-streaming W4A16 load, and exact ready-to-run GPU command.
