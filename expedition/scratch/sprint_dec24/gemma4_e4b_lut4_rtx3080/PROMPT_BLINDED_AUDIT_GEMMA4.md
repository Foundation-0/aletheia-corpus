# Blinded Pre-Publication Audit — Gemma-4-E4B-it Staged Release

You are an independent, strictly read-only pre-publication auditor. DO NOT modify, create, or delete ANY file in the release directory or scratch workspace (write ONLY your final audit report to STDOUT).

## Target Staged Directory
`[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/`

## Mandatory Audit Checks (Read-Only!)
1. **Integrity & Completeness:**
   - Run `cd [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4 && sha256sum -c SHA256SUMS` and confirm 100% pass (note exact file count).
   - Confirm root `config.json`, `model.safetensors`, `tokenizer.json`, `tokenizer_config.json`, `generation_config.json`, `chat_template.jinja`, `gemma4_lut4.py`, `quant_manifest.json`, `eval_nvml_receipt.json`, `LICENSE`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt`, `README.md`, and `FINDINGS.md` are all present and non-empty.
   - Verify ZERO `__pycache__`, `.pyc`, or weight files exist inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (`find [REDACTED_SECRET:unix_home_path]/Projects/expedition -name '*.safetensors' -o -name '*.gguf'`).
2. **Numerical Consistency Across `eval_nvml_receipt.json`, `README.md`, and `FINDINGS.md`:**
   - Cross-check EVERY reported number in `README.md` and `FINDINGS.md` (PPL, ΔPPL, KL, Top-1, tok/s, peak PyTorch/NVML MiB, W, J/tok, tok/J, Wh/run, target counts `292,282` / `16,384` / `255`, checkpoint SHA-256 digests) directly against `eval_nvml_receipt.json` and `SHA256SUMS`. Flag ANY discrepancy!
   - Confirm the provisional NVML disclaimer ("Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)") is present verbatim in BOTH `README.md` and `FINDINGS.md`.
3. **Hygiene, Licensing & Writing Gate (`apros`):**
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/README.md --dupes --strict` and the same on `FINDINGS.md`. Both MUST exit `0` (`0/0` PASS).
   - Scan `README.md`, `FINDINGS.md`, `gemma4_lut4.py`, `quant_manifest.json`, and `eval_nvml_receipt.json` (grep/regex) for ANY leaked `/home/` paths, internal workflow IDs (`Track S*`, `S63`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Strike`, `Round`, `Wave`, internal helper script names like `audit.sh` / `after_score.sh`), secrets, or em-dashes (`—`).
   - Confirm upstream Gemma license and attribution to `google/gemma-4-E4B-it` are accurately preserved.

## Output Format
Print a concise structured audit report listing any P0 (blocker), P1 (must-fix), or P2 (minor) findings, exact verification results, and end with a single final line:
`VERDICT: PASS` or `VERDICT: FAIL`.
