# Gemma-4-E4B-it SphereMap-v3 LUT4 (`H_64 + D_64 + LUT4 + Selective W8`) on RTX 3080 Laptop GPU (8 GiB) — GPT-6.3-Astra

You are building, evaluating head-to-head against BF16 and existing SphereMap-v2 IH-4, and staging a public Hugging Face release for **`google/gemma-4-E4B-it`** using our newly proven **`H_64 + D_64 + Gaussian LUT4 (+ Selective W8 Protection)`** architecture with fused Triton CUDA decode kernels on the local **NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM)**.

## Proven Reference Implementation (Reuse & Adapt!)
- You just achieved a breakthrough on `Dory-2.0-4B` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/dory_lut4.py` (`H_64 + D_64 + LUT4 + Selective W8` beat `Fused IH-4` by `1.51x` decode speed, `-28.5%` J/tok, and `-33.7%` KL from BF16!).
- Existing `Gemma-4-E4B-it` SphereMap-v2 IH-4 baseline (already resident at `30.695 tok/s`, `5.63 GiB`, with pinned CPU per-layer embedding table & `gemma4_spheremap.py`):
  `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/`
- Upstream local BF16 snapshot (`HF_HUB_OFFLINE=1` — zero network needed!):
  `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--google--gemma-4-E4B-it/snapshots/4ecc2ba63bcac23ba4a767fc87025b1450f84c9c`

## Workspace & Hard Guardrails
- Working code/logs/receipts dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_lut4_rtx3080/` (**ZERO model weight files `.safetensors`/`.pt`/`.bin` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` — `WEIGHTS=0`!**).
- Release staging dir: `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` (put any `.work/` temporary packed files inside this staging dir and delete `.work/` cleanly after staging the winner!).
- Python environment: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- **Host/GPU Safety (`K-06`):** Check `nvidia-smi` `< 50 MiB` before starting GPU runs; wrap heavy GPU scripts cleanly, clear CUDA cache + assert `torch.cuda.memory_allocated() == 0` before exit, and verify post-exit `nvidia-smi < 50 MiB`! Keep host RAM headroom safe (`MemAvailable >= 8 GiB`, do NOT hold two full 15 GB BF16 copies in RAM at once — load tensors streaming/layer-by-layer from safetensors!).

## Exact Engineering & Scientific Protocol
1. **Inspect Existing `gemma4_spheremap.py` & `eval_r1_fused_receipt.json` First:**
   - Read the exact WikiText-2 evaluation split/windows, chat prompts, decode benchmark setup, and W8 tied-embedding / pinned CPU per-layer-embedding design in `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/` so our head-to-head comparison is **100% apples-to-apples on identical test tokens and prompts**.
2. **Build & Compare Candidate SphereMap-v3 LUT4 Configurations:**
   - **Arm A (`Gaussian LUT4`):** Per-group size 64, random-sign `D_64` + normalized Hadamard `H_64` rotation, optimal 16-level Gaussian Lloyd-Max LUT4 codebook (packed 2 weights/byte `uint8` + FP16 group RMS scale — ZERO per-layer beam search needed, fast exact nearest-centroid quantization with optional 1-2 scale refits!) across all active text projection matrices (preserving W8 tied token embedding + W8 pinned-CPU per-layer embedding + source-precision norms/small tensors, and cleanly omitting or skipping the 36 dormant shared K/V matrices if verified identical in `modeling` — verify exactness!).
   - **Arm B (`LUT4 + Selective W8 Protected`):** Use fast layerwise calibration sensitivity (e.g. top-K most sensitive `down_proj` or `o_proj` / `lm_head`-adjacent layers based on exact quantization distortion / activation-weighted error on a tiny calibration slice — ZERO test-set leakage!) upgraded to symmetric signed W8 while staying well inside the 8 GiB RTX 3080 VRAM budget (target `<= 5.8 GiB` resident VRAM with full KV cache headroom!).
   - **Fused Triton CUDA Kernel (`gemma4_lut4.py`):** Implement a fast, clean, self-contained Triton `LUT4` GEMV/GEMM kernel (fusing unpack + 16-entry LUT lookup + group scale + online `H_64 + D_64` input transform, plus clean PyTorch fallback for CPU/Metal portability and `load_packed()` loader!). Verify exact numerical agreement (`max_abs_diff < 1e-2` in FP16/BF16) against reference dequantized matmul!
3. **Full Apples-to-Apples Evaluation & Interleaved Real NVML Benchmark on RTX 3080:**
   - **Quality (exact same WikiText-2 raw test split & windows as `gemma-4-e4b-it-spheremap-v2`):** Measure PPL, ΔPPL vs BF16, KL divergence from BF16 (nats/token), and Top-1 token agreement (%) for:
     - `BF16` (reference, reusing exact reference logits/scores if needed or streaming cleanly),
     - `SphereMap-v2 IH-4` (existing staged baseline loaded directly from `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4`),
     - `Gaussian LUT4` (Arm A),
     - `LUT4 + Selective W8 Protected` (Arm B),
     - Plus a quick unrotated-LUT4 ablation on the first 16,384 tokens confirming the `H_64 + D_64` rotation gain!
   - **Decode Speed & Real NVML Power/Energy (`100 Hz` polling, interleaved thermal-drift control across `IH-4`, `Gaussian LUT4`, and `LUT4 + Selective W8`):**
     - Measure 3 repeats of 128 cached greedy decode steps after warmup: median `tok/s`, PyTorch peak allocated MiB, NVML peak MiB, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, and chat coherence sanity check across 4 prompts (arithmetic, python, science, prose).
4. **Release Gate, Staging, Staged Smoke Test & Strict Public HF Hygiene:**
   - Pick the winning LUT4 configuration ONLY if it strictly beats `SphereMap-v2 IH-4` on quality (lower KL from BF16 AND lower PPL) AND beats or strongly matches speed/energy while staying 100% resident on the 8 GiB RTX 3080!
   - Stage the EXACT scored winner into `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` with:
     - `config.json` at root (valid HF config + `lut4_config`), `model.safetensors`, `gemma4_lut4.py`, tokenizer files (`tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja`, `generation_config.json`), upstream `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt` (copied from `gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4`), `eval_nvml_receipt.json`, `quant_manifest.json`, `FINDINGS.md`, `README.md`, and `SHA256SUMS`.
   - Run an independent staged-folder reload + generation + loss + decode smoke test, then delete `.work/` so ONLY clean release files remain.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` before finalizing `README.md`:
     - ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `S63`, `Wave-*`, `Round-*`), ZERO `/home/` paths, ZERO em-dashes (`—`).
     - Explicit NVML disclaimer (board-level GPU power telemetry, not wall-plug total system energy, uncontrolled laptop variables).
     - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/README.md --dupes --strict` exits `0` (`0/0` PASS)!
     - Verify `sha256sum -c SHA256SUMS` passes 100%, `WEIGHTS=0` added in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`, and post-exit `nvidia-smi < 50 MiB`!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_lut4_rtx3080/FINDINGS.md` (`<= 35` lines) with exact tables and SHA-256.
   - **DO NOT upload to Hugging Face Hub** — leave staged and sealed for blinded cross-family audit!
