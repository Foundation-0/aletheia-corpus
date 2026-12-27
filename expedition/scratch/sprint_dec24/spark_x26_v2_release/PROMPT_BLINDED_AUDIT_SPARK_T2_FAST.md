# Fast Cross-Family Audit — `Spark-X2.6-4B` Tier 2 `IH-4` (`SOP-13` Pre-Publish Gate)

Perform a strict, independent, **ZERO-EDIT** pre-publish audit of `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/` and `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/spark_x26_v2_eval_receipt.json`.
**DO NOT modify any file in `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/`!**
**CRITICAL PERFORMANCE RULE:** NEVER open or dump `tokenizer.json`, `vocab.json`, `merges.txt`, `model.safetensors`, `baseline.txt`, or `after.txt` into your context! Verify those large files ONLY via `sha256sum -c SHA256SUMS` in bash!

## Execute These 5 Exact Checks via Bash / Python (`CUDA_VISIBLE_DEVICES=""`)
1. **Integrity & Determinism:**
   - Run `(cd tier2_cuda_metal_ih4 && sha256sum -c SHA256SUMS)` -> confirm `100% OK` and report exact file count.
   - Verify `r4_I_B.json == r4_I_O_B.json == r4_I_B_Werror.json` AND `packed_I_B.json == packed_I_O_B.json == packed_I_B_Werror.json` byte-for-byte via `sha256sum`.
2. **Exact Receipt Verification (`spark_x26_v2_eval_receipt.json` + `tier2_cuda_metal_ih4/eval_nvml_receipt.json` + `quant_manifest.json`):**
   - Print via short python script: exact payload bytes/GiB, mean SQNR dB, PPL, Top-1%, KL, Logit RMSE, prefill/decode tok/s, NVML avg W / J-per-tok / tok-per-J / Wh, peak VRAM MiB, `post_exit_vram_mib`, NaN/Inf counts, AND all 9 generated text completions (3 prompts × BF16/Tier1/Tier2) to verify Tier 2 `IH-4` coherence and confirm Tier 1 `LUT4` genuinely warrants `HOLD`.
3. **Outlier Root-Cause Check (Tier 1 `+62.13%` vs Tier 2 `+4.75%` PPL):**
   - From `quant_manifest.json` / `spark_x26_v2_eval_receipt.json`, report the bottom-5 lowest-SQNR tensors in Tier 1 vs Tier 2 (especially `down_proj` vs rotated `other_w4` projections!).
4. **SOP-13 Hygiene & License Gate (excluding raw HF tokenizer blobs `tokenizer.json`, `vocab.json`, `merges.txt`, `model.safetensors`):**
   - Scan `config.json`, `generation_config.json`, `tokenizer_config.json`, `special_tokens_map.json`, `chat_template.jinja`, `configuration_spark.py`, `modeling_spark.py`, `spark_spheremap.py`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `quant_manifest.json`, `eval_nvml_receipt.json`, `SHA256SUMS` for: `/home/`, `/Users/`, secrets, internal IDs (`Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`), or model/vendor audit leaks.
   - Check file permissions (`chmod 600` on `model.safetensors`?) and confirm `Apache-2.0` + pinned upstream commit `12ccdad6047e5a42fc84915b73ec854b50b6cba5`.
5. **Write Verdict File:**
   - Write ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/BLINDED_AUDIT_VERDICT_R2.md` (`<=30` lines) summarizing every verified number, bottom-5 Tier 1 vs Tier 2 SQNR tensors, any hygiene/permission items to fix before publish, and ending with ONE explicit verdict:
     `AUDIT_VERDICT: PASS_TIER2_HOLD_TIER1` OR `AUDIT_VERDICT: BLOCKED` (with exact blocking items).
