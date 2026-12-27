You are a Hugging Face model release staging engineer (`CUDA_VISIBLE_DEVICES=""`, do NOT touch the GPU).

Target staged directory:
`$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/`

Reference receipts (read carefully to ensure 100% exact numerical and structural fidelity — ZERO invented or rounded-wrong numbers!):
- `$HOME/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/FINDINGS_QWEN35_9B_V2.md`
- `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/eval_r1_fused_receipt.json`
- `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/quant_manifest.json`
- `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/config.json`
- `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/qwen35_spheremap.py`
- `$HOME/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/exp2_qwen35_cliff_predictor.json` (copy this clean receipt into the release dir too if not already there, OR reference only files actually committed in the release dir — better: copy `exp2_qwen35_cliff_predictor.json` into the release dir so every reported predictor number is directly backed by a committed JSON receipt in the repo, and include it in `SHA256SUMS`!).

### Exact Tasks
1. **Check `eval_r1_fused_receipt.json` & `config.json`:**
   - Verify `eval_r1_fused_receipt.json` contains `file_sha256` with `"config.json"`, `"model.safetensors"`, and `"qwen35_spheremap.py"` matching the exact SHA-256 of the files on disk! If `file_sha256` exists and is missing `"config.json"`, add `"config.json": "<exact_sha256>"` (and do NOT mutate any measured numbers!).
   - Verify `config.json` is valid JSON with `architectures` and `model_type` so Hugging Face sets `trackDownloads: true`.
   - Copy `$HOME/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/exp2_qwen35_cliff_predictor.json` into the release directory (rename cleanly to `cliff_predictor_receipt.json` so there is ZERO internal `exp2` ID in filenames or prose!).
2. **Write `README.md` (Hugging Face Model Card) in Raz's voice (`apros` gate `0/0`):**
   - Must start with valid HF YAML frontmatter:
     - `license: apache-2.0`
     - `base_model: Qwen/Qwen3.5-9B`
     - `base_model_relation: quantized`
     - `pipeline_tag: text-generation`
     - `language: [en]`
     - `tags: [spheremap, ih4, quantization, triton, cuda, hadamard, qwen3_5, 4-bit]`
   - **ZERO internal IDs** anywhere in YAML, prose, tables, or filenames: NO `Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `Wave-*`, NO `/home/` paths, NO em-dashes (`—`).
   - **Exact grounded numbers ONLY** (verify every single number against `eval_r1_fused_receipt.json`, `quant_manifest.json`, `cliff_predictor_receipt.json`, `qwen35_spheremap.py`, and `stat`):
     - Architecture & parameter breakdown: text-only 8,953,803,264 parameters; 200 projections in IH-4 (4.25 bpw, H_64 Hadamard-rotated), 2 untied tables (embedding & lm_head) in W8, 225 tensors in source precision; exact `model.safetensors` file size (5,784,731,624 bytes, 5.1685 bpw file-level) vs tensor payload size (check `quant_manifest.json` so file vs payload are unambiguously distinguished!).
     - RTX 3080 Laptop 8 GiB 128-token greedy decode comparison (BF16 streamed 23 blocks vs IH-4 resident): 0.814 vs 20.173 tok/s (~24.8x), 6,761 vs 6,205 MiB peak board VRAM (plus allocated MiB), 41.510 vs 3.951 J/tok (~10.5x), 33.77 vs 79.71 W at 100 Hz NVML, Chat PPL 10.5080 vs 10.1881 on 261 shifted chat targets, 86.97% Top-1 agreement (227/261), KL 0.066375 nats, 0 NaN/Inf logits, 0 triple-repeat sequences.
     - **Mandatory NVML power/energy disclaimer:** explicitly mark power and energy readings as provisional (`UNCONTROLLED_LAPTOP_NOT_CLAIMED` — single laptop thermal/power state, not a controlled datacenter benchmark).
     - **Transparent honest limits:**
       - Greedy prompt parity: 4/5 exact matches; explicitly report P2 (`3x + 7 = 28`) where BF16 answered `7` and IH-4 answered `9`, noting independent FP32 unpack and token-by-token prefill also give `9` (so it is 4-bit quantization noise on a tight logit margin, -2.875 vs +1.75, not a Triton kernel bug).
       - Runtime fused GEMV scope: check exact batch-size / CUDA-graph / fallback branches in `qwen35_spheremap.py` so every statement matches code line-for-line!
       - Metal execution is untested on this release (CUDA/Triton verified on RTX 3080 Laptop; cross-silicon Metal format compatibility ready).
       - Text-only weights (vision tower excluded if omitted — verify exact scope from `quant_manifest.json`!).
     - **Ancestry head-to-head vs prior `ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs`:**
       - `5,784,731,624` vs `7,973,535,744` bytes (`-2,188,804,120` bytes / `-27.45%`), `5.1685` vs `7.1242` file bpw, `4.25` vs `4.5025` projection bpw, mean projection SQNR `22.3463` vs `20.3662` dB (`+1.9801` dB overall, `+2.4299` dB on `down_proj`: `22.3555` vs `19.9257` dB), transparently noting different hardware/corpora for the prior H200 runtime numbers.
     - **Coordinate-basis outlier analysis (from `cliff_predictor_receipt.json`):**
       - Report the 32-layer `down_proj` unrotated LUT4 vs H_64 IH-4 SQNR (`19.7753` mean vs `22.3555` dB mean) and the out-of-sample predictor correlations (`mean column max/RMS` Spearman `-0.7247, p = 0.0005`; `mean row max/RMS` `-0.5356, p = 0.0020`; `excess kurtosis` `-0.5363, p = 0.0025`; vs `s1/s2` `-0.4439, p = 0.0145`, `max/RMS` `+0.1459, p = 0.418`).
     - Minimal quick-start Python snippet matching `qwen35_spheremap.py`'s actual CLI / API verbatim, plus license attribution (`Apache-2.0`, upstream `Qwen/Qwen3.5-9B`) and BibTeX.
   - Gate `README.md` with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict` until `0/0`!
3. **Reseal `SHA256SUMS` & Run Publish Dry-Run:**
   - Generate sorted `SHA256SUMS` covering EVERY file in the directory except `SHA256SUMS` itself; verify `sha256sum -c SHA256SUMS` 100% OK.
   - Run:
     `bash [REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --type model --repo ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 --dir "$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4" --sha256 765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 --dry-run`
   - Do NOT upload yet (dry-run only; blinded audit comes next!).
   - Fix any dry-run failure until `DRY_RUN_COMPLETE=PASS` and exit code `0`.

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen35_9b_v2_release/STAGING_RECEIPT.md` (<= 28 lines) summarizing file count, `SHA256SUMS` status, `APROS=0/0`, `DRY_RUN_COMPLETE=PASS`, and exact `model.safetensors` & `qwen35_spheremap.py` SHA-256s.
