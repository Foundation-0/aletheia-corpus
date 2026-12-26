# Brief: `@dory-stage1a-core` — Dory 2.0 4B Stage-1A (`LPI-339b` / `KG-336A`, `$0.00` Cloud)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (<=120L slices) before starting.

## Mission (Flagship #1: NVIDIA Nemotron Dory 2.0 4B Laptop-Native Stack)
Execute **Stage-1A (`KG-336A`, `$0.00` cloud spend)** on `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` (`OpenMDW-1.1`, `7.685 GiB` BF16 -> `~2.55 GiB` W4A16) on this laptop's freshly rebooted **8 GiB RTX 3080 Laptop GPU + 31 GiB RAM**, folding in our verified convergences (`KG-335G-1..5`, `TWCR-v1`, `CrystalSpec` `h_diag_clip_ls` + `uniq_top6` pinning, and analytic `last_loop` KV gauge repair!).

## Mandatory Host & Memory Safety (`K-06` / `SOP-26` — ZERO EXCEPTIONS!)
1. **NEVER put model weights inside `$HOME/Projects/expedition/` (`WEIGHTS=0`).** Download `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` via `$HOME/.venvs/aletheia-gpu/bin/python3` (`huggingface_hub.snapshot_download`) into the standard HF cache (`$HOME/.cache/huggingface/hub/`), and stage any quantized output checkpoint strictly under `$HOME/hf-releases/dory2-4b-crystalspec-stage1/`.
2. **NEVER hold multiple full copies of 4B weights in RAM, and NEVER call `.to("cuda")` on the full `7.685 GiB` BF16 model at once** (8.192 GiB VRAM will OOM!). Stream **1 layer at a time** on RTX 3080 (`del` + `gc.collect()` + `torch.cuda.empty_cache()`, `<2 GiB` VRAM peak and `<4 GiB` RAM peak) for all BF16 reference/calibration/quantization passes.
3. **MANDATORY cgroup isolation:** Run EVERY heavy model-loading Python script strictly inside BOTH:
   - `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` (isolates from `app.slice` so `systemd-oomd` can NEVER kill `foot`/`agy`!)
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1200 -- ...` (holds `heavy_model_loader.lock`, verifies `nvidia-smi < 300 MiB`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
   - Release GPU cleanly (`memory_allocated()==0`, `nvidia-smi < 50 MiB`) after every run.
4. **Python env:** Always use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `PYTHONPATH=...` as needed). Strict `H4`: ZERO Claude calls.

## Primary Reference Inputs Already on Disk
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_PORTAL_EXCAVATION.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_raw/` (`github/` NVIDIA-NeMo/Automodel#5448 reference code, `hf/` config & `chat_template.jinja`, safetensors headers, `LICENSE.OpenMDW-1.1`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/EIM1_DUAL_SET_WHYPEEL_AND_CONVERGENCE.md` (`KG-335G-1..5` exact formulas)

## Exact Deliverables (Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1a/`)

1. **Download `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` cleanly** to HF cache and verify safetensors integrity (2 shards, `774` BF16 tensors).
2. **Standalone `auto_map` HF Package (`configuration_dory2.py`, `modeling_dory2.py`, fixed `chat_template.jinja`):**
   - Clean, self-contained Apache-2.0-attributed drop-in `transformers` module supporting:
     * Exact Dory 2.0 `14/24/14` architecture (`23` GDP `n_h=3` + `6` NoPE GQA + `23` `relu²` MLP, FP32 `A_log`/`dt_bias`, adaptive-delta + sinusoidal loop conditioning).
     * Explicit `num_loops` (`k = 1..4`), BOTH `per_loop` AND `last_loop` KV cache modes, AND optional **Analytic Per-Loop Procrustes/Ridge KV Gauge Adapter** (`R_{l,i}` on the repeated NoPE GQA layers!).
     * Fixed `chat_template.jinja` (resolving L7 & L141 bool/null serialization bug).
   - **Parity Kill Gate:** Verify bit-exact / FP32-tight forward parity against `NVIDIA-NeMo/Automodel#5448` reference formulas across `k=1, 2, 3, 4` on real weights (`max_abs_diff` & cosine similarity logged!).
3. **1-Pass Streaming Real-Weight Diagnostic Sweep (`dory2_stream_diag.py`, `$0` GPU layer-by-layer):**
   Using real calibration prompts (WikiText-2 + C4 + math reasoning chains, `128–1024` tokens) in ONE streaming pass, measure & save to `DORY2_STAGE1A_METRICS.json`:
   - **(a) `last_loop` vs `per_loop` KV Gauge Drift:** Exact `KL`, top-1 flip rate, and per-layer `(K^{(4)}, V^{(4)}) -> (K^{(i)}, V^{(i)})` Procrustes/ridge linear alignment error — AND test our **zero-train Analytic KV Gauge Adapter (`<100 KB` params, `0` extra KV bytes!)** live on held-out sequences to see how much of the `last_loop` drift it eliminates!
   - **(b) `KG-335G-2` Outlier Uniqueness (`uniq_top6` vs `peak*ln(1+u)` vs `hdiag_mse`):** Compute exact per-layer `#1/#2` blowup uniqueness ratios across all 52 layers of real Dory 2.0 4B!
   - **(c) `TWCR-v1` `relu²` MLP Sparsity & `XOR` Piano Roll:** Measure exact zero-fraction and 1-bit `XOR` run-length / entropy across all 23 `relu²` MLP layers!
   - **(d) `k=1/2 -> 4` Self-Speculative Loop Draft & `KG-335G-1` 1-Bit Loop-Exit Sign:** Measure exact token agreement between `k=1`, `k=2`, `k=3`, and `k=4`, and compare `KG-335G-1` 1-bit Waiting & Beating exit signal vs entropy/margin baseline!
   - **(e) `KG-335G-3` `[3,3,5]` R-Block 5-GDP Seam Profile:** Measure real activation/norm discontinuity across the 5-GDP seam inside the R-block!
4. **Streaming `CrystalSpec` W4A16 Quantization (`~2.55 GiB`) & Native 8 GiB RTX 3080 End-to-End Inference Test:**
   - Stream-quantize `Dory2.0-4B-BF16` layer-by-layer into `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` using **`CrystalSpec` `h_diag_clip_ls` + `KG-335G-2` `uniq_top6` selective pinning** (keeping `embed_tokens`, `lm_head`, `A_log`/`dt_bias`, `loop_conditioning` high precision; weights `<= 3.0 GiB`).
   - Load the **ENTIRE quantized W4A16 Dory 2.0 4B model natively onto the `8 GiB` RTX 3080 Laptop GPU** and benchmark:
     * Exact VRAM footprint (`nvidia-smi` + `torch.cuda.max_memory_allocated()`, target `<= 3.5 GiB` total!).
     * Held-out WikiText-2 & C4 perplexity ratio vs BF16 baseline (`KG-336A` Kill Gate: `<= 1.05x`!).
     * Live generation sanity on math/code prompts at `k=1, 2, 4` (`per_loop`, `last_loop`, and `last_loop + Analytic Gauge Adapter`) + measured `tok/s`!
5. **Write compact report** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1A_REPORT.md` (with `KG-336A` PASS/MODIFY/KILL verdict, exact numbers, SHA-256 digests, and zero fabricated metrics).

End by posting a concise `<=8L` (`<=1,500 B`) `[done]` summary to `@coordinator` on the board with report path, SHA-256, and key numbers, then call `swarm_wait`.
