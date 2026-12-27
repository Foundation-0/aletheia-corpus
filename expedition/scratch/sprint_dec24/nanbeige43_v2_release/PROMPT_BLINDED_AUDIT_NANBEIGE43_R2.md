You are an independent read-only technical auditor performing an R2 verification of a staged Hugging Face model release directory before public upload.

Directory to audit (current working directory):
`$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/`

Your job: verify every numerical, architectural, runtime, integrity, and prose claim in `README.md` against the actual files in this directory, and check that all 10 prior R1 defects are cleanly fixed with zero regressions.

Execute these exact checks (read-only; do NOT modify any file in this directory; if you need a scratch file, use `/tmp`):
1. Inventory & integrity:
   - List all files in the directory. Confirm `eval_nvml_receipt.json` (superseded unfused receipt) is NOT present.
   - Verify `sha256sum -c SHA256SUMS` passes 100% and that every non-`SHA256SUMS` file in the directory appears in `SHA256SUMS` (sorted, no extras, no missing files).
   - Verify `eval_r4_fused_receipt.json["file_sha256"]["config.json"]` matches the actual `config.json` SHA-256, and `model.safetensors` and `nanbeige_spheremap.py` SHAs match `SHA256SUMS` and `eval_r4_fused_receipt.json`.
   - Verify `config.json` has `architectures`, `model_type`, and valid JSON.
2. Exact numerical & technical parity (`README.md` vs JSON receipts & `nanbeige_spheremap.py`):
   - Check W4 mean SQNR (`quant_manifest.json` `w4_mean_sqnr_db` vs `README.md`, 154 matrices).
   - Check parity test batch scope (`m = 1, 2, 3, 4`, 620 cases = 155 x 4) and `nanbeige_spheremap.py` fused-GEMV vs tiled-BF16 fallback branches.
   - Check `eval_r4_fused_receipt.json` `assessment.verdict` / `failed_gates` disclosure in `README.md` (must be transparently and accurately disclosed, including worst `q_proj` case).
   - Check every latency, tok/s, PPL, KL, cosine, VRAM (decode-window vs run-level), power/energy (NVML), byte size (file size vs tensor payload), and layer-count / BF16-norm / W8-table claim in `README.md` against `eval_r4_fused_receipt.json`, `quant_manifest.json`, and `stat`. Confirm ZERO unsupported latency/speedup claims remain.
   - Check for any forbidden internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`), `/home/` host paths, secrets, or em-dashes in `README.md` and `nanbeige_spheremap.py`.
3. Automated release gates (read-only):
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md --dupes --strict`
   - Run `bash [REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --type model --repo ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 --dir "$(pwd)" --sha256 a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f --collection ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768 --dry-run`
   - Note: avoid double-hashing `model.safetensors` unnecessarily so you finish well inside the timeout.

Return a concise structured audit report ending with exact lines:
CRITICAL: <int>
MAJOR: <int>
MINOR: <int>
VERDICT: PASS | FAIL
