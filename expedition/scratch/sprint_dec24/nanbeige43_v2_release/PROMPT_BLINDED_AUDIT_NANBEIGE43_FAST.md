You are performing an independent, blinded, read-only release audit of a staged public model release directory.

Target directory (READ-ONLY — do NOT modify or write any files anywhere; output your structured audit report directly to stdout):
`$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4`

Fast, rigorous rules:
- NEVER read `model.safetensors`, `tokenizer.json`, or `tokenizer.model` into your context!
- Read any file >450 lines in `<=450` line slices.
- Use `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B` for Python checks.

Execute ALL 4 checks directly and concisely (target <=2 minutes total):
1. **Fail-Closed Dry-Run Publish Gate & Prose Gate (single shell command):**
   - Run `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --type model --repo ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 --dir "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4" --message "Blinded audit dry-run" --sha256 a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f --dry-run` (verifies root `config.json`, license + `NOTICE_UPSTREAM_LICENSE.txt`, README fetch, no pycache, leak scan, internal ID scan, full `SHA256SUMS` coverage, receipt `file_sha256` parity, and `model.safetensors` SHA-256).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/README.md" --dupes --strict`.
2. **Numerical & Policy Cross-Check (`README.md` vs Receipts & `config.json`):**
   - Read `README.md` completely (`~190` lines) and cross-check EVERY headline metric (14.42 tok/s, 6.29 tok/s, 2.29x, 5.17 J/tok, 8.27 J/tok, 3,329 MiB, Layer-0 0.813 ms / 0.831 ms vs 3.297 ms, chat PPL 119.68 vs 136.84, Top-1 79.24%, KL 0.2777, Direct 4/5, Thinking 2/2, FP32 parity 620/620 & 8.58e-6, BF16 min_cos 0.99999315, W4 SQNR 22.34-22.37 dB, 154 W4 matrices, SHA-256 hashes, license `apache-2.0`, `base_model: Nanbeige/Nanbeige4.3-3B`) directly against `eval_r4_fused_receipt.json`, `eval_nvml_receipt.json`, `quant_manifest.json`, and `config.json` via a single Python script.
   - Verify `README.md` contains the mandatory `### Energy Efficiency & Power Profile` subsection labeled `Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)` AND the verbatim disclaimer *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."* plus honest scope disclosures (BF16 near-zero cancellation, laptop thermal caveat, and distinguishing R2 unfused `eval_nvml_receipt.json` vs R4 fused `eval_r4_fused_receipt.json`).
3. **Runtime Code Audit (`nanbeige_spheremap.py`):**
   - Read `nanbeige_spheremap.py` (`~479` lines, in 2 slices <=300L) and check for mathematical/stride/Hadamard-normalization/Triton-masking bugs, bare `assert`s, hardcoded paths, or silent fallback traps.
   - Run 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) compile+import+AST bare-assert check on `nanbeige_spheremap.py`.

Output strictly at the end:
- `CRITICAL:` (blocking defects, or `0`)
- `MAJOR:` (substantive accuracy/code/policy defects, or `0`)
- `MINOR:` (optional polish notes, or `0`)
- `VERDICT:` strictly `PASS` or `FAIL` (pass only if `CRITICAL == 0` and `MAJOR == 0`).
