# RTX 3080 (`sm_86`) GPU Strike 3: Flagship #6 — `NVIDIA-Nemotron-3.5-Decision-8B-BF16` (`SphereMap-v3 LUT4` + `tensor-xray` + Real NVML Telemetry)

You are building, evaluating, diagnosing (`tensor-xray`), and locally staging **Flagship #6 (`nemotron-3.5-decision-8b-spheremap-v3-lut4`)** under `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/` on the local NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB VRAM, 31 GiB system RAM).

**CRITICAL — DO NOT UPLOAD TO HUGGING FACE HUB!**
This strike ONLY builds, evaluates, audits, and stages locally under `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`. Explicit PI sign-off is required before any public upload (`publish_hf_artifact.sh` may ONLY be checked with `--dry-run`, NEVER live upload!).

## Primary Inputs & Skills (Read First!)
1. Mandatory skills to follow strictly:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. Existing verified Flagship `SphereMap-v3 LUT4` pipelines (mirror their exact artifact structure, Triton LUT4 kernels, teacher KL / PPL protocol, and NVML ctypes telemetry!):
   - `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_4b_lut4_rtx3080/` (`build.py`, `quantize.py`, `dory_lut4.py`, `evaluate.py`, `telemetry.py`, `stage.py`)
   - `$HOME/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_lut4_rtx3080/` (`protocol.py`, `teacher.py`, `gemma4_lut4.py`, `evaluate.py`, `telemetry.py`)
   - `$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` and `$HOME/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` (inspect `README.md`, `FINDINGS.md`, `quant_manifest.json`, `eval_nvml_receipt.json`, `SHA256SUMS` schema!).
3. `tensor-xray` (v1.0.1, numpy-only safetensors/subspace diagnostics):
   - `$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/tensor_xray_pr_work/`

## Strict Host Safety, Memory & `K-06` Rules
- **ZERO Weights in `expedition/` (`WEIGHTS=0`):** NEVER write `.safetensors`, `.bin`, `.pt`, `.gguf`, or model caches inside `$HOME/Projects/expedition/`.
  - Download upstream BF16 weights into the standard Hugging Face cache (`$HOME/.cache/huggingface/hub/` via `hf download nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16` — note `$HOME` has ~145 GiB free).
  - Stage ALL release artifacts and quantized `.safetensors` exclusively in `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`.
  - Keep ONLY small Python build/eval scripts, JSON/CSV metrics, and receipts in `$HOME/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/`.
- **Python Environment:** Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `PYTHONDONTWRITEBYTECODE=1`). Check `HF_HUB_OFFLINE` is NOT set during the initial `hf download`, then run quantization/eval with `HF_HUB_OFFLINE=1`!
- **Host Guard (`K-06`) & 8 GiB VRAM Discipline:**
  - Wrap GPU quantization and GPU evaluation steps in:
    ```bash
    python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- <cmd>
    ```
  - Note: `NVIDIA-Nemotron-3.5-Decision-8B-BF16` is a 34-layer, `hidden_size=4096` dense `ministral3`-type Transformer (`NemotronForDecision`, ~16 GB BF16).
    - Stream quantization **layer-by-layer / shard-by-shard** on CPU+GPU so peak system RAM stays safe (`MemAvailable` never crashes) and peak VRAM stays `< 6.5 GiB` (`PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, chunk logits `< 8 GiB`, call `torch.cuda.empty_cache()` between layers/phases!).
    - For BF16 teacher reference on an 8 GiB GPU: either run layer-wise / CPU-offloaded BF16 forward pass on fixed deterministic held-out eval windows (matching `gemma4_e4b_lut4_rtx3080/teacher.py`!) to save exact BF16 teacher logits/logprobs first, free CPU+GPU memory completely, and THEN load the `~4.5-5.0 GB` `SphereMap-v3 LUT4` model cleanly onto RTX 3080 (`cuda:0`) for fast exact evaluation + decode throughput + real NVML power/energy telemetry!
  - Also check carefully whether `NemotronForDecision` uses a standard causal-LM head or custom decision/classification/reasoning head (`config.json` + upstream `README.md` + safetensors keys!) — preserve ALL non-quantized / head / embedding / norm tensors faithfully so the quantized checkpoint loads cleanly and matches upstream behavior!
- **Post-Run GPU Check:** Confirm `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` shows `< 50 MiB` and `0%` util after completion.
- **No Unbounded Processes:** Cap CPU threads (`OMP_NUM_THREADS=4`), never use `pkill -f` or `killall`.

## Exact Tasks
1. **Fetch & Inspect Upstream `nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16`:**
   - Download full snapshot via `hf download nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16` (record exact upstream commit SHA and license file(s) from upstream repo!).
   - Inspect `config.json`, tensor index (`model.safetensors.index.json`), upstream `LICENSE` / `NOTICE` / model card, and exact architecture (`NemotronForDecision` / `ministral3` — verify whether `transformers` in `$HOME/.venvs/aletheia-gpu` loads it natively or needs custom loader / `trust_remote_code`).
2. **Quantize to `SphereMap-v3 LUT4` (`g=64`) on RTX 3080:**
   - Build clean reproducible scripts in `$HOME/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/` (`build.py`, `quantize.py`, `nemotron_lut4.py`, `evaluate.py`, `telemetry.py`, `run_tensor_xray.py`, `stage.py`).
   - Quantize all linear projection matrices cleanly using the verified `SphereMap-v3 LUT4` (`g=64`, per-group scale + 16-entry optimal codebook) pipeline, keeping embeddings, norms, and sensitive head layers (and any small routing/decision head) in BF16/FP16 per our Flagship #1-#5 recipe (report exact quantized vs kept parameter counts, total checkpoint bytes, effective bits-per-parameter, and exact layer-wise SQNR / cosine / max-abs reconstruction error!).
   - Save quantized weights cleanly into `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/model.safetensors` (or sharded safetensors if >5 GiB, plus matching `nemotron_lut4.py` self-contained loader that passes a fresh round-trip load + forward inference smoke test on RTX 3080!).
3. **Run `tensor-xray` Pre- vs Post-Quantization Diagnostics:**
   - Run `tensor-xray` (`$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/tensor_xray_pr_work/`) across upstream BF16 shards and the quantized `SphereMap-v3 LUT4` dequantized weights (or layer-wise spectral/subspace diagnostic) to record:
     - Top singular-value preservation, effective rank / entropy drift, outlier layers (which exact layers suffer highest LUT4 distortion, and why!), saved in `tensor_xray_report.json` inside `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`.
4. **Full RTX 3080 Evaluation & Real NVML Telemetry (`SOP-13`):**
   - Run deterministic held-out evaluation matching `gemma4_e4b_lut4_rtx3080/` (`eval_protocol.json`, `eval_windows.json`):
     - Exact BF16 teacher vs `SphereMap-v3 LUT4` perplexity (`PPL`), mean/median KL divergence, top-1 and top-5 next-token agreement, and if `NemotronForDecision` exposes decision/reasoning benchmark behavior, test deterministic prompts too!
     - Measure steady-state RTX 3080 decode throughput (`tok/s`), TTFT, peak VRAM (`torch.cuda.max_memory_allocated` + `nvidia-smi` peak), AND real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, raw trace in `nvml_decode.csv.gz` + `eval_nvml_receipt.json`) with explicit disclaimer noting laptop whole-board NVML readings include idle/VRAM/display overhead!
   - Also test a naive uniform 4-bit RTN baseline (`g=64`) on the EXACT same eval windows (or layer-wise reconstruction error + held-out PPL/KL comparison!) so we honestly prove whether `SphereMap-v3 LUT4` beats uniform RTN-4 on `Nemotron-3.5-Decision-8B-BF16` — and report honestly if any layer or metric ties or regresses!
5. **Stage Cleanly in `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`:**
   - Include: quantized `model.safetensors`, `config.json`, `nemotron_lut4.py`, tokenizer files (`tokenizer.json`, `tokenizer_config.json`, etc.), upstream `LICENSE` + `NOTICE_UPSTREAM`, `quant_manifest.json`, `eval_protocol.json`, `eval_windows.json`, `eval_nvml_receipt.json`, `nvml_decode.csv.gz`, `tensor_xray_report.json`, `README.md` (HF model card with valid YAML frontmatter matching Flagships #1-#5!), `FINDINGS.md`, and sealed `SHA256SUMS`!
   - **External Writing Gate (`apros 0/0` STRICT):**
     - `README.md` and `FINDINGS.md` MUST follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`:
     - ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `#45xx`, `V19`, `V20`, `Flagship #6`), ZERO `/home/` paths, ZERO em-dashes (`—`), ZERO model/vendor/CLI names of our agents.
     - Run `verify_apros_gate.py --dupes --strict` on BOTH `README.md` and `FINDINGS.md` until **`0 failure(s), 0 warning(s)`**!
   - Verify `sha256sum -c SHA256SUMS` is `100% OK` inside `$HOME/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`, confirm `WEIGHTS=0` inside `$HOME/Projects/expedition/`, and run `publish_hf_artifact.sh --dry-run` (ONLY `--dry-run`! NEVER live push!) if applicable to verify SOP-13 readiness.
6. **Cleanup & Receipt:**
   - Verify `nvidia-smi` `< 50 MiB` VRAM, `0%` GPU util.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/ASTRA_GPU_STRIKE3_RECEIPT.md` summarizing:
     - Upstream commit SHA & license
     - Quantized checkpoint size, effective bpp, peak VRAM, round-trip load smoke test
     - Exact BF16 teacher vs `SphereMap-v3 LUT4` vs RTN-4 metrics (PPL, KL, top-1/top-5 agreement, decode tok/s)
     - Real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`)
     - Key `tensor-xray` structural/outlier findings
     - `SHA256SUMS` count & `verify_apros_gate.py --dupes --strict` (`0/0`) + `WEIGHTS=0` in `expedition/` + post-run `nvidia-smi` reading.
