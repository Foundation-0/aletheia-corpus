# Task: Build, Quantize & Live-Eval `Nanbeige/Nanbeige4.3-3B` SphereMap-v2 (Tier 1 ANE/SM86 + Tier 2 CUDA/Metal IH-4) on RTX 3080

You are an ML quantization & GPU systems engineer (`gpt-6.3-astra`). Build, quantize, verify, and live-evaluate **`Nanbeige/Nanbeige4.3-3B`** (pinned commit `1839e48bbb22c1991b1b7ff53122a26d981fc82d`, `apache-2.0`, `4,169,800,704` params, `7.7669 GiB` BF16 -> `~2.5386 GiB` SphereMap-v2, `22L x 2` Dual-Loop = 44 effective layers, `512K` RoPE) reusing the proven `SphereMap-v2` quantization engine from `$HOME/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/` and `$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/`.

## Non-Negotiable Safety & Hygiene Rules (`K-06`, `SOP-13`, `R4`)
1. **`WEIGHTS=0` in `expedition/`:** ALL downloaded snapshots (use standard HF cache `$HOME/.cache/huggingface/hub` or `$HOME/hf-releases/.cache`) and ALL generated quantized checkpoints / staging folders MUST live ONLY under **`$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/`** (`tier1_ane_sm86/` and `tier2_cuda_metal_ih4/`). Put **ZERO** `.safetensors`, `.bin`, `.pt`, `.gguf`, or weight blobs anywhere inside `$HOME/Projects/expedition/`!
2. **Host Guard (`K-06`):** Wrap EVERY GPU run with:
   ```bash
   time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 \
     python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- \
     "$HOME/.venvs/aletheia-gpu/bin/python" -I -B ...
   ```
   Verify `POST_EXIT_VRAM_MIB < 50`, `torch.cuda.memory_allocated() == 0` on teardown, chunk logits (`<=8` tokens per chunk, `<8 GiB` VRAM), and stream BF16 reference layers cleanly if BF16 exceeds `8 GiB` VRAM (just as `spark_x26_v2_release` did!).
3. **Reuse & Adapt Proven SphereMap-v2 Stack:**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/` and `$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/` first.
   - Inspect `Nanbeige/Nanbeige4.3-3B`'s `config.json`, `model.safetensors.index.json`, and modeling/dual-loop execution code cleanly before coding! Check whether `$HOME/.venvs/aletheia-gpu/bin/python` `transformers` loads it natively or requires reviewed pinned upstream modules (`deps/` under release root if needed, never polluting `$HOME/.venvs/aletheia-gpu`).
   - **CRITICAL CHECK ON DUAL-LOOP WEIGHTS:** Verify how `22L x 2` dual-loop layers share weights/norms/caches so quantized matrices are stored ONCE (no accidental 2x duplication) and forward-pass loop count/RoPE matches BF16 identically!
   - Quantize **BOTH** tiers with exact SphereMap-v2 layout (`quant_core.py`):
     - **Tier 1 (`tier1_ane_sm86`):** SphereMap-v2 LUT4 (`34 * R * ceil(K/64)` bytes, shared 16-entry LUT, W8 embeddings/lm_head, BF16 norms/control/gates) -> `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier1_ane_sm86/`.
     - **Tier 2 (`tier2_cuda_metal_ih4`):** SphereMap-v2 IH-4 (`34 * R * ceil(K/64)` bytes, coarse+fine IH-4, W8 embeddings/lm_head, BF16 norms/control/gates) -> `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/`.
   - Copy upstream tokenizer, config, generation_config, modeling files (if custom), `LICENSE` (`apache-2.0`), and `NOTICE_UPSTREAM_LICENSE.txt` into each release folder (`chmod 644` on all non-script files).
4. **CPU Self-Test & `3x R4` Determinism:**
   - Write `test_nanbeige43_v2_release_cpu.py` (zero bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`) testing packing/unpacking round-trip, dual-loop indexing, SQNR sanity, zero-NaN/Inf, and exact manifest/byte math across `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
5. **Live RTX 3080 GPU Evaluation (Real NVML Telemetry!):**
   - Evaluate BOTH Tier 1 (`ANE/SM86`) and Tier 2 (`CUDA/Metal IH-4`) AND the BF16 / streaming reference on live RTX 3080 using the identical Dory/Spark SOP-13 eval passages + 3 concrete greedy generation prompts (math, code, prose).
   - Record real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak allocated VRAM MiB, `post_exit_vram_mib < 50`, decode `tok/s`, prefill `tok/s`) plus **per-tensor / per-projection SQNR breakdown** (so we immediately see whether Tier 1 `LUT4` holds quality or trips any outlier gate like Spark did!).
   - Save full receipts in `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/` AND compact metrics JSON (ZERO weights!) in `$HOME/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/metrics/`.
   - **Kill Gates (Honest Law 3/4):** Verify `NaN = 0`, `Inf = 0`, coherent non-repetitive generation, exact PPL / Top-1% / KL / Logit RMSE vs BF16, and clearly state `READY_FOR_AUDIT` or `HOLD` for each tier separately.
   - **DO NOT upload to Hugging Face yet** (staging + live eval + `SHA256SUMS` ONLY!).

## Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/`)
- `FINDINGS.md` (`<=30` lines, exact numbers, verdict per tier, `3x R4` SHA-256, `WEIGHTS=0` proof, `POST_EXIT_VRAM_MIB`)
- `quant_core.py`, `quantize_nanbeige43_v2.py`, `test_nanbeige43_v2_release_cpu.py`, `run_nanbeige43_v2_gpu.sh`
- `metrics/nanbeige43_v2_eval_receipt.json`
- `SHA256SUMS` in both code dir and `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/{tier1_ane_sm86,tier2_cuda_metal_ih4}/`
