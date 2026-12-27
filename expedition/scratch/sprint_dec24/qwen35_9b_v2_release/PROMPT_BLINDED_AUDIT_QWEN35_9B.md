You are an independent read-only technical auditor performing a blinded pre-publication audit of a staged Hugging Face model release directory.

Directory to audit (current working directory):
`$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/`

Your job: verify every numerical, architectural, runtime, integrity, license, and prose claim in `README.md` against the actual files in this directory (`eval_r1_fused_receipt.json`, `quant_manifest.json`, `cliff_predictor_receipt.json`, `config.json`, `qwen35_spheremap.py`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`).

Execute these exact checks (read-only; do NOT modify any file in this directory; put any scratch file under `/tmp`):
1. Inventory & integrity:
   - List all files in the directory. Confirm `SHA256SUMS` covers EVERY non-`SHA256SUMS` file (sorted, no extras, no missing files) and `sha256sum -c SHA256SUMS` passes 100%. Note: avoid redundant hashing of the 5.78 GB `model.safetensors` beyond `sha256sum -c` so you finish fast!
   - Confirm `eval_r1_fused_receipt.json["file_sha256"]` includes `"config.json"`, `"model.safetensors"`, and `"qwen35_spheremap.py"` matching actual hashes.
   - Confirm `config.json` is valid JSON with `architectures` and `model_type`.
2. Exact numerical & technical parity (`README.md` vs JSON receipts & `qwen35_spheremap.py`):
   - Verify parameter counts (`8,953,803,264` text-only, `200` IH-4 projections, `2` W8 untied tables, `225` source-precision tensors), file size (`5,784,731,624` bytes, `5.1685` file bpw) vs tensor payload size, and projection `4.25` bpw.
   - Verify every RTX 3080 benchmark metric (tok/s, power W, J/tok, Hz, peak board & allocated VRAM, Chat PPL, Top-1, KL, 0 NaN/Inf, 0 triple repeats, P1-P5 4/5 with transparent P2 disclosure + FP32 unpack check) against `eval_r1_fused_receipt.json`.
   - Verify kernel parity metrics (`FP32` max abs err & min cosine, `BF16` min cosine, tested shapes & `M` values) and verify every runtime claim in `README.md` (fused GEMV branches, CUDA graph replay, fallback path, quick-start snippet API) against actual `qwen35_spheremap.py` source lines!
   - Verify SQNR distribution (`min/median/mean/max`, `down_proj` raw LUT4 vs H_64 IH-4), prior-model ancestry comparison (`5,784,731,624` vs `7,973,535,744` bytes, `+1.98 dB`, `+2.43 dB` on `down_proj`, different hardware/corpora disclaimer), and all 6 predictor correlations/p-values against `quant_manifest.json` and `cliff_predictor_receipt.json`.
   - Confirm `UNCONTROLLED_LAPTOP_NOT_CLAIMED` NVML disclaimer and "Metal untested" + "text-only" scope disclosures are present and unambiguous.
   - Check for ANY forbidden internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `Wave-*`), `/home/` host paths, secrets, or em-dashes in `README.md`, `qwen35_spheremap.py`, and filenames!
3. Automated release gates (read-only):
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict`
   - Run `bash [REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --type model --repo ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4 --dir "$(pwd)" --sha256 765fd241eac57cc950d6f2f145f63680252de85b74ec2256526f6990eca4af7d --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 --message "Dry-run audit check" --dry-run`

Return a concise structured audit report ending with exact lines:
CRITICAL: <int>
MAJOR: <int>
MINOR: <int>
VERDICT: PASS | FAIL
