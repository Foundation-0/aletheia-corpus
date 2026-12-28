# Blinded Independent Audit of Locally Staged Flagship #6 (`nemotron-3.5-decision-8b-spheremap-v3-lut4`)

You are performing a strictly read-only, blinded, zero-trust pre-publish audit of our locally staged Hugging Face release:
- Staged release dir: `[REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`
- Local scripts/receipt dir: `$HOME/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/`

Write your verdict report (`<= 2800 bytes`) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/AUDIT_FLASH_NEMOTRON_FLAGSHIP6_VERDICT.md`

**STRICT RULES:**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), READ-ONLY ON RELEASE DIR, ZERO HF UPLOADS!** Never run `hf upload`, never run `publish_hf_artifact.sh` without `--dry-run`, NEVER modify any file in `[REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`.
- Do NOT mention any agent model, vendor, tier, or CLI names in the verdict report.
- Never run `pkill -f` or `killall`.

## 7 Mandatory Pre-Publish Checks
1. **SHA-256 & File Hygiene:** Verify `sha256sum -c SHA256SUMS` is `100% OK` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4/`; confirm `0` `__pycache__/`, `.pyc`, `.html`, `.lake/`, or stray temp files; confirm `WEIGHTS=0` inside `$HOME/Projects/expedition/scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/` (0 `.safetensors`/`.bin`/`.pt`/`.gguf` files in `expedition/`!).
2. **Upstream License & Provenance:** Verify upstream `LICENSE` and `NOTICE` / `NOTICE_UPSTREAM` exist, are non-empty, match upstream `OpenMDW 1.1` license requirements, and `README.md` accurately cites upstream `nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16` and exact commit SHA.
3. **YAML Frontmatter & External Writing Gate (`apros 0/0`):** Verify `README.md` has valid Hugging Face YAML frontmatter (`base_model`, `license`, `tags`, etc.), and run:
   `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict`
   on BOTH `README.md` and `FINDINGS.md` — confirm `0 failure(s), 0 warning(s)`, `0` internal IDs (`LPI-`, `SOP-`, `Track S`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `#45xx`, `Flagship #6`, `V19`, `V20`), `0` `/home/` host paths, `0` em-dashes (`—`).
4. **NVML Telemetry & JSON Consistency:** Independently inspect `eval_nvml_receipt.json`, `eval_protocol.json`, `eval_windows.json`, `quant_manifest.json`, `tensor_xray_report.json` (or equivalent filenames in the staged dir!), verify real NVML telemetry fields (`nvml_avg_power_w`, `energy_j_per_tok` / `J/read`, `energy_tok_per_j`, `energy_wh_run`) and explicit laptop whole-board power disclaimer are present and consistent!
5. **Claim-to-Artifact Reconciliation:** Independently verify EVERY headline number in `README.md` and `FINDINGS.md` (parameter counts, byte sizes, effective bpp, BF16 vs `SphereMap-v3 LUT4` vs `Uniform RTN-4` PPL/KL/Top-1/Top-5/native decision 8/8/reads-per-sec/J-per-read, peak VRAM, and `tensor-xray` layer findings) directly against the sealed JSON/CSV files — report `0` mismatches or exact failing lines!
6. **Loader & Code Hygiene (`0` Bare `assert`s):** Run AST check across `*.py` files in the staged release dir and `scratch/sprint_dec24/nemotron35_8b_lut4_rtx3080/` (confirm `0` bare `assert`s in verification scripts, `0` hardcoded `/home/` paths in staged `*.py` files, valid Python syntax via `py_compile` in temp dir).
7. **Dry-Run Publish Check:** Confirm `SHA256SUMS` remains untouched (`100% OK`) and report exact SOP-13 readiness status (`READY_FOR_PI_SIGNOFF` or exact list of defects to fix before asking PI!).

Start `AUDIT_FLASH_NEMOTRON_FLAGSHIP6_VERDICT.md` with:
`# Blinded Pre-Publish Audit — Verdict: PASS` (or `FAIL`)
Include a 7-row check table with exact counts and `Defects found: <N>`.
