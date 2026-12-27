# Blinded Independent Release Audit — Dory-2.0-4B Staged Checkpoint

You are performing a strict, read-only, blinded release audit of a staged public model release directory before upload.
Target directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/`

## Mandatory Read-Only Checks
Do NOT modify any file. Inspect everything directly and report exact facts:
1. **Integrity & Completeness (`SHA256SUMS` & Root Files):**
   - Verify all listed files in `SHA256SUMS` exist and match their SHA-256 digests (`sha256sum -c SHA256SUMS` inside the target directory).
   - Confirm `config.json` exists at the repository root, is valid JSON, includes `architectures`, `model_type`, and `lut4_config`, and matches the upstream model config fields.
   - Confirm `model.safetensors`, `dory_lut4.py`, `modeling_dory2.py`, `configuration_dory2.py`, tokenizer files, `LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`, `eval_nvml_receipt.json`, `quant_manifest.json`, `README.md`, and `FINDINGS.md` are all present and non-empty, and ZERO `.work/` or `__pycache__` artifacts remain.
2. **Metric & Receipt Consistency (`README.md` & `FINDINGS.md` vs `eval_nvml_receipt.json`):**
   - Cross-check every reported number in `README.md` and `FINDINGS.md` (WikiText-2 PPL, ΔPPL, KL from BF16, Top-1 agreement, tok/s, PyTorch peak MiB, NVML peak MiB, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `model.safetensors` byte size & SHA-256, protected layer indices) against `eval_nvml_receipt.json` and `quant_manifest.json`. Flag ANY mismatch!
3. **External Prose, Privacy & License Hygiene:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/README.md --dupes --strict` (and also on `FINDINGS.md`) and record exact exit status and counts.
   - Scan ALL text/JSON/Python files in the staged directory for:
     - Any `/home/` or local user paths,
     - Any secrets, tokens, API keys, or emails,
     - Any internal project identifiers (e.g., `Track S`, `EXP-`, `KG-`, `SOP-`, `CS-`, `LPI-`, `AUDIT-`, `R4`, `S63`, `Wave-`, `Round-`, `#45`),
     - Any em-dashes (`—`, U+2014) in `README.md` or `FINDINGS.md`.
   - Confirm YAML frontmatter in `README.md` specifies `base_model`, `license`, and accurate tags, and confirm explicit NVML telemetry disclaimer is present (board-level GPU power telemetry, not wall-plug total system energy, uncontrolled laptop variables).
4. **Code Hygiene (`dory_lut4.py`):**
   - Parse `dory_lut4.py` cleanly (`ast.parse`), confirm zero hardcoded local paths, zero network calls, zero unsafe `eval`/`exec`, and verify `config.json`'s `lut4_config` matches `dory_lut4.py`'s loader expectations.
5. **Output Verdict:**
   - Write your concise audit report to stdout (`<= 40` lines) listing exact pass/fail for items 1–4, any P0/P1/P2 defects found, and end with an unambiguous final line:
     `VERDICT: PASS` (ONLY if zero P0 and zero P1 defects exist) or `VERDICT: FAIL`.
