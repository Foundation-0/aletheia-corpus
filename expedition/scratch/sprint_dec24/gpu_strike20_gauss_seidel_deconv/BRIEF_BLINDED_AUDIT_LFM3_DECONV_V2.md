# Blinded 7-Gate Independent Verification Audit: LFM3-1.7B Scale Deconvolution v2

You are an independent adversarial auditor performing a blinded 7-gate verification of a candidate release package and its companion standalone deliverable. Audit ONLY the files on disk. Do not trust claims in the report without verifying them directly from primary JSONs, code, safetensors headers, and a fresh cold GPU reload check.

**Execution Efficiency Note:** Batch Gates 1–3 and 5–7 into 1–2 concise standalone Python audit scripts (run from a temp file inside `gpu_strike20_gauss_seidel_deconv/` and delete before finishing), and run Gate 4 in 1 single GPU-guarded Python script. Do not waste turns on single-file micro-commands.

## Target Artifacts to Audit
1. **Staged Model Package:** `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/`
2. **Baseline Reference Package (for exact byte/tensor diff):** `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4/` (if present; also compare against v1 `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` if present)
3. **Standalone Study Deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/`
4. **Summary Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/ASTRA_GPU_STRIKE20_REPORT.md`

## Mandatory 7 Gates (Run ALL Independently; Zero Shared Verification Shortcuts)

### Gate 1: Manifest, File Inventory & Zero-Byte Storage Parity
- Run `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/` AND inside `deliverable/` (confirm every file is listed and `0` stray/unhashed files, `0` `__pycache__`/`.pyc`, `0` weight blobs inside `deliverable/`).
- Using a standalone Python script (via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, reading raw safetensors JSON header + raw tensor bytes without trusting `storage.json`), verify:
  - Exact byte size of `model.safetensors` (`1,304,068,752` B) matches baseline `LFM3-1.7B-SphereMap-LUT4` (`0 B` delta).
  - Exact count of changed vs byte-identical tensors: confirm ONLY the 153 scale tensors changed, ALL 153 packed weight matrices, embeddings, norms, and metadata header are byte-for-byte identical, and zero `NaN`/`Inf`/zero/negative scale anomalies exist.

### Gate 2: Protocol Integrity, Pre-Test Freeze & Contamination Audit
- Inspect `deliverable/PROTOCOL.md`, `deliverable/freeze.py`, `deliverable/results/freeze.sha256`, `deliverable/inputs.py`, `deliverable/choose.py`, `deliverable/audit.py`.
- Verify that calibration (48 windows), hyper-validation (8 windows), selection (8 windows), and all 4 test splits (`Wiki 2K`, `Wiki 16K`, `GSM8K`, `ARC-C`) are strictly disjoint, with zero token 8-gram or 64-character overlap and no test leakage into selection.
- Independently verify the `freeze.sha256` hash against the frozen artifact(s) referenced in `PROTOCOL.md`.
- Verify the exact causal caveat stated in the report (how `M2` vs `GS1`/`GS2`/`GS_block` differ in initialization and penalty scheme) is accurately reflected in both `README.md` and `deliverable/README.md` (no overclaiming that Gauss-Seidel vs Jacobi order alone was isolated).

### Gate 3: Independent Claim-to-JSON Reconciliation (Zero Unverified Numbers)
- Parse EVERY primary JSON in `deliverable/results/` and `measurements.json` in the staged model package.
- Reconcile EVERY single number reported in:
  1. `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/README.md`
  3. `ASTRA_GPU_STRIKE20_REPORT.md`
- Specifically verify: forward KL (`A`, `v1`, `S1`, `M2`, `GS1`, `GS2`, `GS2_damp`, `GS_block`, `BEST`, and ALL reflected nulls `N_*`), percentage reductions, percentage-point gains over `v1`, reference text perplexity (`A`, `v1`, `BEST` — verify whether `A` PPL is disclosed and whether the honest `BEST vs v1` PPL trade-off is clearly disclosed in BOTH READMEs!), win counts (`56/56` vs `A`, `51/56` vs `v1`, `0/56` null wins), greedy agreement (`GSM`, `ARC`), reflection ratio `R`, NVML power/energy/tok/s/VRAM parity, and pinned base revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`.

### Gate 4: Independent Cold GPU Reload & Exact Bit-for-Bit Logit Parity
- Wrap GPU execution via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 300 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <your_temp_script>`
- Cold-load `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/` on `cuda:0` (with `HF_HUB_OFFLINE=1`) using its own `lut4.py` and verify:
  - Non-trivial forward pass produces finite logits with zero `NaN`/`Inf`.
  - Independently recompute forward KL against teacher (or compare cold-reloaded student logits against `deliverable/results/cold.json` / `parity.json` / `audit.json` on at least 2 test windows) to verify cold-reloaded `model.safetensors` matches the reported `BEST` (`M2`) checkpoint to numerical tolerance (`< 1e-5` or exact match).
  - Verify `torch.cuda.memory_allocated() == 0` after cleanup and delete any temporary audit script you create.

### Gate 5: R4 Multi-Mode CPU & Test Parity
- Run `test_cpu.py` in the staged model package AND any CPU unit/test scripts in `deliverable/` under all three R4 modes (`PYTHONDONTWRITEBYTECODE=1`):
  - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`
  - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B`
  - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error`
- Confirm `0` bare `assert`s in production/test code where `-O` would strip checks, `0` warnings, `0` `__pycache__` artifacts created.

### Gate 6: Public-Release Hygiene, Privacy, Licensing & Internal-ID Scrub
- Scan EVERY text, markdown, python, and JSON file in BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/` and `deliverable/` (both raw text AND decoded JSON strings) for:
  - Host paths (`/home/`, `/Users/`, `/tmp/`, `shahid`, usernames)
  - Internal IDs (`LPI-`, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `STRIKE19`, `STRIKE20`, `sprint_dec24`, `#45`, `#50`, internal repo paths like `Projects/expedition`)
  - Secrets/tokens (`hf_`, `ghp_`, `sk-`, `AKIA`)
  - Em dashes or AI-prose artifacts: run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on BOTH `README.md` files (and `deliverable/PROTOCOL.md`). MUST be `0/0`.
- Verify upstream `LICENSE` and `NOTICE` (LFM Open License v1.0 or exact LiquidAI upstream license) are intact and properly attributed in `README.md`.

### Gate 7: Scientific Integrity & Statistical Validity Check
- Verify there is zero p-hacking, zero cherry-picking, zero unacknowledged degradation (specifically check the reference-text PPL difference vs `v1` and greedy match counts `0/8 GSM`, `1/8 ARC` — verify both are disclosed plainly in `README.md`!).
- Verify whether any file in `hf-releases/...-v2/` or `deliverable/` contains broken relative links or missing files.

## Output Requirement
Write your complete audit report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/BLINDED_AUDIT_LFM3_DECONV_V2.md`

Start line 1 with either `# VERDICT: PASS` or `# VERDICT: FAIL` (use `FAIL` if ANY gate has a blocking discrepancy, leak, `apros` violation, missing disclosure, or numerical mismatch — list every exact file/line defect so a surgical fix pass can cure it cleanly). Keep total report concise and crisp (`<= 120` lines) with a 7-gate summary table and exact evidence. Clean up any temporary audit scripts before finishing.
