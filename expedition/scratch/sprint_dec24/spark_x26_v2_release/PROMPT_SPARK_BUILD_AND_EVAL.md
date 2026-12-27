# Task: Build, Quantize & Live-Eval `XHToken/Spark-X2.6-4B` SphereMap-v2 (Tier 1 ANE/SM86 + Tier 2 CUDA/Metal IH-4) on RTX 3080

You are an ML quantization & GPU systems engineer (`gpt-6.3-astra`). Execute Post-Dory Rank #1 from `$HOME/Projects/expedition/scratch/sprint_dec24/POST_DORY_FRONTIER_BLUEPRINT.md`: build, quantize, verify, and live-evaluate **`XHToken/Spark-X2.6-4B`** (pinned commit `12ccdad6047e5a42fc84915b73ec854b50b6cba5`, `apache-2.0`, `4,112,079,360` params, `7.6593 GiB` BF16 -> `~2.1910 GiB` SphereMap-v2) reusing the proven `SphereMap-v2` quantization engine from `$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/`.

## Non-Negotiable Safety & Hygiene Rules (`K-06`, `SOP-13`, `R4`)
1. **`WEIGHTS=0` in `expedition/`:** ALL downloaded snapshots (use standard HF cache `$HOME/.cache/huggingface/hub` or `$HOME/hf-releases/.cache`) and ALL generated quantized checkpoints / staging folders MUST live ONLY under **`$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/`** (e.g. `tier1_ane_sm86/` and `tier2_cuda_metal_ih4/`). Put **ZERO** `.safetensors`, `.bin`, `.pt`, `.gguf`, or weight blobs anywhere inside `$HOME/Projects/expedition/`!
2. **Host Guard (`K-06`):** Wrap EVERY GPU run (quantization if GPU-accelerated, and live RTX 3080 eval) with:
   ```bash
   time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 \
     python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
     --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- \
     "$HOME/.venvs/aletheia-gpu/bin/python" -I -B ...
   ```
   Verify `POST_EXIT_VRAM_MIB < 50`, `torch.cuda.memory_allocated() == 0` on teardown, and chunk logits (`<8 GiB` VRAM — remember our Dory v2 OOM fix in `dory_v2_release/quantize_dory_v2_release.py`!).
3. **Reuse & Adapt Proven Dory v2 Stack (Do NOT reinvent from scratch!):**
   - Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/{quant_core.py,quantize_dory_v2_release.py,test_dory_v2_release_cpu.py,run_dory_v2_release_gpu.sh,DORY_V2_RELEASE_PLAN.md}` first.
   - Inspect `XHToken/Spark-X2.6-4B`'s `config.json`, `model.safetensors.index.json`, and architecture class (hybrid sliding-window + head-gated attention, check whether `transformers` in `$HOME/.venvs/aletheia-gpu/bin/python` loads it natively or with `trust_remote_code` — check cleanly before coding!).
   - Quantize **BOTH** tiers with exact SphereMap-v2 layout (`quant_core.py`):
     - **Tier 1 (`tier1_ane_sm86`):** SphereMap-v2 LUT4 (`34 * R * ceil(K/64)` bytes, shared 16-entry LUT, W8 embeddings/lm_head, BF16 norms/control/gates) -> `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier1_ane_sm86/`.
     - **Tier 2 (`tier2_cuda_metal_ih4`):** SphereMap-v2 IH-4 (`34 * R * ceil(K/64)` bytes, coarse+fine IH-4, W8 embeddings/lm_head, BF16 norms/control/gates) -> `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/`.
   - **Also save upstream tokenizer, config, generation_config, and upstream `LICENSE` (`apache-2.0`)** into each release folder so `SOP-13` HF staging is immediately ready!
4. **CPU Self-Test & `3x R4` Determinism:**
   - Write `test_spark_v2_release_cpu.py` (zero bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`) testing packing/unpacking round-trip, SQNR sanity, zero-NaN/Inf, head-gated attention weight preservation, and exact manifest/byte math across `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
5. **Live RTX 3080 GPU Evaluation (Real NVML Telemetry!):**
   - Evaluate BOTH Tier 1 (`ANE/SM86`) and Tier 2 (`CUDA/Metal IH-4`) AND the BF16 / streaming-layer reference on live RTX 3080 (identical eval corpus & logit-chunked KL/RMSE/top-1/PPL + 3–5 concrete greedy generation prompts as `dory_v2_release` so results are directly comparable!).
   - Record real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak allocated VRAM MiB, `post_exit_vram_mib < 50`, decode `tok/s`, prefill `tok/s`) in JSON receipts inside `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/` AND copy compact JSON metrics (NO weights!) to `$HOME/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/metrics/`.
   - **Kill Gates (Honest Law 3/4):**
     - Verify `NaN = 0`, `Inf = 0`, coherent non-repetitive generation on all prompts, sensible PPL (vs reference), mean SQNR (report exact dB for both tiers), and exact packed GiB footprint (`~2.19 GiB`).
     - If `XHToken/Spark-X2.6-4B` requires a custom `transformers` version or encounters an architectural blocker, diagnose cleanly and do NOT fake numbers.
   - **DO NOT upload to Hugging Face yet** (staging + live eval + `SHA256SUMS` ONLY; we will run blinded audit + `apros 0/0` card check before `publish_hf_artifact.sh`).

## Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/`)
- `quant_core.py` (verbatim or cleanly adapted), `quantize_spark_x26_v2.py`, `test_spark_v2_release_cpu.py`, `run_spark_x26_v2_gpu.sh`
- `metrics/spark_x26_v2_eval_receipt.json` (both tiers: exact GiB, mean SQNR dB, PPL, top-1%, mean KL, logit RMSE, generation samples, real NVML watts/J-per-tok/tok-per-J/Wh, peak VRAM, `post_exit_vram_mib`)
- `SHA256SUMS` for both code dir AND `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/{tier1_ane_sm86,tier2_cuda_metal_ih4}/`
- Compact `FINDINGS.md` (`<= 28` lines) with verbatim headline metrics, `3x R4` SHA-256, `WEIGHTS=0` check in `expedition/`, and exact paths under `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/`.
