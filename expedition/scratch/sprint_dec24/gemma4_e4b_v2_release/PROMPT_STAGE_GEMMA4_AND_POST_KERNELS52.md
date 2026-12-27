# Stage Gemma-4-E4B-it HF Model Card + Dry-Run AND Post SOP-25 SQNR-vs-PPL Proof to Moissanite-Labs/kernels#52

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## MANDATORY SKILL READS FIRST
Before editing ANY README or posting ANY GitHub comment or running ANY HF script, read BOTH skill files in full:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Task 1: Author `README.md`, Re-Seal `SHA256SUMS`, and Pass Dry-Run for `ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`
Target staging directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/`
Source receipts to read carefully (ALL numbers in `README.md` MUST match exact primary JSON receipts on disk — zero invented numbers!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release/FINDINGS_GEMMA4_E4B_V2.md`
- `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/eval_r1_fused_receipt.json`
- `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/cliff_predictor_receipt.json`
- `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/quant_manifest.json` (header/summary keys)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike3_lut4_inversion/FINDINGS_LUT4_INVERSION.md` (out-of-sample WikiText-2 comparison showing IH-4 `56.13` vs DL3 `63.35`, KL `0.3421` vs `0.4361`, Top-1 `74.9%` vs `70.6%` — confirming IH-4 is the fidelity flagship!)
- Also inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/README.md` (which just passed R2 blinded audit `0/0/0` and went LIVE on HF!) as a clean structural reference for YAML frontmatter (`base_model`, `license`, `pipeline_tag`, `tags`), NVML telemetry table + `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer, upstream Gemma license/attribution (`NOTICE_UPSTREAM_LICENSE.txt` / `LICENSE`), and usage instructions (`gemma4_spheremap.py`).

Steps:
1. Write `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/README.md` obeying EVERY rule of `aletheia-hf-publish` and `apros`:
   - Exact YAML frontmatter matching `google/gemma-4-E4B-it` (`license: gemma`, `base_model: google/gemma-4-E4B-it`, `pipeline_tag: text-generation`, etc. — verify exact license string from `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`!).
   - Highlight the key verified engineering achievements: `30.695 tok/s` resident in `2,931 MiB` peak VRAM on an 8 GiB RTX 3080 Laptop (`9.45x` faster and `4.6x` lower energy `2.58` vs `11.89 J/tok` than BF16 streamed `3.249 tok/s`, `5/5` deterministic probe pass, CPU-resident W8 Per-Layer Embeddings using `0 MiB` GPU VRAM, exact `mean row max/RMS` Spearman `rho = -0.9629, p = 0.0005` across all `42` `down_proj` layers with `+5.91 dB` peak Hadamard recovery and singular values preserved to `<= 3.07e-11`, plus why `IH-4` beats rotated `LUT4` on KL, Top-1, and WikiText-2!).
   - ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`), ZERO `/home/` paths, ZERO em dashes (U+2014).
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/README.md --dupes --strict` and iterate until **`0` failures / `0` warnings**!
3. Regenerate `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/SHA256SUMS` covering ALL files in the directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%!
4. Run the official HF publish script in **DRY-RUN mode ONLY** (do NOT upload live yet — we run an independent cross-family blinded audit first!):
   Check the exact script path from `aletheia-hf-publish/SKILL.md` (`publish_hf_artifact.sh --dry-run --message "Dry run Gemma-4-E4B-it SphereMap v2 IH-4"` ...) and verify `DRY_RUN_COMPLETE=PASS`!

## Task 2: Post Exact SQNR-vs-PPL Mathematical Proof & 3-Model RTX 3080 Parity Table to `Moissanite-Labs/kernels#52`
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike3_lut4_inversion/FINDINGS_LUT4_INVERSION.md`.
2. Draft `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike3_lut4_inversion/KERNELS52_SOP25_RESOLUTION.md` sharing our newly proved resolution of the `-1.44 dB` weight-SQNR vs `33x` PPL-loss puzzle with the Apple Silicon M1 Max team:
   - Exact algebraic decomposition: `log(PPL_q / PPL_p) = mean D_KL(p_t || q_t) + mean (p_t - e_{y_t})^T d_t`.
   - On the 244-token Spark Metal study, `IH-4` has `0.0713` nats KL (`0.071275 - 0.022913`) while `DL3` (`LUT4`) has `55%` larger KL `0.1106` nats (`0.110583 - 0.108970`); target alignment canceled `98.5%` of `LUT4`'s KL on those 4 passages.
   - Out-of-sample WikiText-2 (512 targets) + KL + Top-1 across ALL THREE architectures on RTX 3080 (`Spark-X2.6-4B`, `Gemma-4-E4B-it`, `Qwen3.5-9B`) consistently confirm `IH-4` wins fidelity on every metric (`Spark`: KL `0.0715` vs `0.1096`, Top-1 `84.0%` vs `79.5%`, WT2 `10.99` vs `11.23`; `Gemma-4`: KL `0.3421` vs `0.4361`, Top-1 `74.9%` vs `70.6%`, WT2 `56.13` vs `63.35`; `Qwen3.5`: KL `0.0664` vs `0.1099`, Top-1 `87.0%` vs `82.4%`, WT2 `7.79` vs `8.35`), while fused `DL3` (`H_64+D_64+LUT4`) wins speed & energy (`Spark` `24.87` vs `11.96 tok/s`, `3.12` vs `6.66 J/tok`; `Gemma-4` `38.33` vs `30.68 tok/s`; `Qwen3.5` `24.08` vs `19.69 tok/s`; Spark projection-only `54.09` vs `40.44 sweeps/s` = `1.34x` vs Metal `1.53x`)!
   - Clear Pareto takeaway for both silicon backends: **`IH-4` as fidelity default, signed `DL3` (`LUT4`) as speed/efficiency turbo tier**, AND always evaluate KL + Top-1 + out-of-sample WikiText-2 alongside short-passage PPL!
   - Remember: `kernels#52` ALREADY has our footer (`> Automated posting by agentic team with human oversight.`) — DO NOT duplicate the footer!
   - ZERO internal IDs (`SOP-25`, `EXP-*`, `Wave-*`, etc.), ZERO em dashes (U+2014), ZERO `/home/` paths!
3. Run `verify_apros_gate.py KERNELS52_SOP25_RESOLUTION.md --dupes --strict` (`0/0` PASS!), post to `Moissanite-Labs/kernels#52`, fetch live back and verify `0/0` PASS!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gemma4_e4b_v2_release/STAGE_AND_KERNELS52_RECEIPT.md` (`<=20` lines) recording:
- Gemma-4 `README.md` `apros 0/0`, `SHA256SUMS` count (`N/N OK`), `publish_hf_artifact.sh --dry-run` `DRY_RUN_COMPLETE=PASS` verdict,
- Live `kernels#52` comment URL + live `apros 0/0` check.
