You are executing Wave 3C (NON-CLAUDE — Mistral-5 Flash, honoring permanent H4) to package our completed LPI-143 Two-Way Tomographic Model Specializer (Direction 1: 6/6-gate certified 1,244-tensor Inkling-2-Mini-Base vs Inkling-2-Mini tomography + U-3 deconfounding + SOP-27 peel; Direction 2: honest 3-seed Qwen2.5-0.5B GSM8K white-box transfer test) onto a clean feature branch `feat/tomographic-specializer` in `[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp` (`Moissanite-Labs/transverse-interp`).

CRITICAL CONSTRAINTS:
1. **MANDATORY `apros` (SOP-24):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) BEFORE writing `README.md` or `PR_BODY.md`! Write in Raz's genuine voice (concise, causally dense, honest uncertainty, British spelling where natural, zero stock AI intros or hype).
2. **ZERO remote git/gh calls:** Do NOT run `git push` or `gh pr create`! Create the local branch `feat/tomographic-specializer` off `main`, stage, verify, and `git commit` locally; the coordinator will handle `git push` and `gh pr create` standalone.
3. **STRICT HYGIENE & HONESTY GATES:**
   - `WEIGHTS=0`: ZERO `.safetensors`, `.bin`, `.pt`, `.parquet`, or model checkpoints in the repo!
   - ZERO `[REDACTED_SECRET:unix_home_path]` (or any unix home path) anywhere in tracked files (use relative paths or repo-relative paths, scrub any `[REDACTED_SECRET:unix_home_path]/...` paths from copied JSON receipts before committing — e.g. replace local cache snapshot paths with HF repo IDs `thinkingmachines/Inkling-2-Mini-Base`, `thinkingmachines/Inkling-2-Mini`, `Qwen/Qwen2.5-0.5B`!).
   - ZERO internal IDs anywhere in tracked files or PR body (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`, `P71*`, `#45xx`, `K-06`, `U-3` internal codes -> write plain scientific phrasing like "metric-basis deconfounding" or "recursive mechanistic analysis"!).
   - **FIX TWO KNOWN DIRECTION-1 WORDING SLIPS BEFORE COMMITTING:**
     (a) MXFP8 E8M0 scales: raw key `w13_e8m0_scale_changed_rate` mean = `0.2050` means **20.5% changed / 79.5% unchanged** (NOT "20.5% unchanged"!). Verify directly from `full_run/TOMOGRAPHY_DISCOVERY_REPORT.json`!
     (b) Remove any false claim that 1-D norm vector `PR/min = 0.0004` (`1/2304`) is a "matrix rank-1" discovery — it is simply a 1-D vector artifact.
   - **HONEST DIRECTION-2 REPORTING (Law 4):** Present BOTH Direction 1 (all 1,244 tensors, 6/6 audit gates PASS, 27/27 held-out certified laws, metric-basis deconfounding of the smooth early-diffuse → late-selective expert Gini ramp `0.0235 → 0.0895`, bitwise-frozen 23-layer vision encoder, 201,024-token vocabulary X-ray, FWHT Hadamard tail stability) AND Direction 2's honest `NULL_NO_DIFFERENCE` cross-architecture transfer test on `Qwen2.5-0.5B` + GSM8K (`Uniform=0.6431` vs `Inkling_Blueprint=0.6437` Wilcoxon `p=0.788`, while `Inverted_Prior_Null=0.6448` degrades significantly vs Uniform at `p=0.02995`, CI `[-0.0029, -0.0004]`), explaining clearly WHY cross-architecture MoE priors (whose dominant axes are router↔expert co-adaptation and rank-64 loop controllers) match Uniform on a 20-step dense attention-only SFT while starving `Q/K` hurts.

Source directory (read-only inputs):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/`
  * `tomographic_specializer_engine.py`
  * `deterministic_auditor.py`
  * `deconfound_u3_gini.py`
  * `whitebox_specializer_transfer.py`
  * `full_run/AUDIT_RESULT.json`, `full_run/INKLING2_SPECIALIZATION_BLUEPRINT.json`, `full_run/U3_DECONFOUNDED_GINI_RECEIPT.md`, `full_run/SOP27_WHY_PEEL_FULL.md`
  * `full_run_dir2_cpu/TRANSFER_VERDICT.json`, `full_run_dir2_cpu/FINDINGS_DIR2_TRANSFER.md`
  (Do NOT commit the 2.36 MB `TOMOGRAPHY_DISCOVERY_REPORT.json` if it bloats the repo; include the compact receipts `AUDIT_RESULT.json`, `INKLING2_SPECIALIZATION_BLUEPRINT.json`, `TRANSFER_VERDICT.json`, scrubbed of host paths, plus exact SHA-256 of the full 1,244-tensor report!)

Target repo: `[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp`
1. Check `git status` and ensure `main` is clean; create branch `feat/tomographic-specializer` from `main`.
2. Create folder `tomographic-specializer/` containing:
   - `README.md` (`apros` prose, clear structure, reproducible commands, full tables for Direction 1 + Direction 2 + deconfounding + mechanistic peel)
   - `src/tomographic_specializer_engine.py`, `src/deterministic_auditor.py`, `src/deconfound_u3_gini.py`, `src/whitebox_specializer_transfer.py` (check 0 bare `assert`s, 0 `[REDACTED_SECRET:unix_home_path]` defaults/paths, clean CLI defaults!)
   - `results/audit_result.json`, `results/inkling2_specialization_blueprint.json`, `results/transfer_verdict_qwen25_05b_cpu.json` (scrubbed of any `[REDACTED_SECRET:unix_home_path]` paths and internal IDs!)
   - `docs/MECHANISTIC_ANALYSIS.md` (clean, `apros`-edited mechanistic analysis & deconfounding report with the E8M0 `79.5% unchanged` fix and zero 1-D norm-rank-1 echo!)
3. Run strict verification on ALL Python scripts inside `tomographic-specializer/src/`:
   - 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `--self-test` for `tomographic_specializer_engine.py` and `whitebox_specializer_transfer.py` (use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), plus `deterministic_auditor.py` syntax/self-check.
   - Run a grep audit across the ENTIRE `tomographic-specializer/` folder verifying:
     * `0` occurrences of `/home/` or `shahid`
     * `0` internal IDs (`LPI-`, `SOP-`, `EXP-`, `Track S`, `AUDIT-`, `P71`, `CS-`, `KG-`, `K-06`)
     * `0` bare `assert` statements in `.py` files
     * `0` binary weight files (`WEIGHTS=0`)
4. Commit cleanly to `feat/tomographic-specializer` and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/PR_BODY.md` (`apros`-voiced PR description) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/PR_PACK_RECEIPT.md` (`<=30` lines with commit SHA, file list, R4 verification results, grep-audit counts).
