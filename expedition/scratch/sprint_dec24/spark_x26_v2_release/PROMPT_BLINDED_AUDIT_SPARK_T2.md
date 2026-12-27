# Blinded Read-Only Release Audit — `Spark-X2.6-4B` Tier 2 `IH-4` (`SOP-13` Pre-Publish Gate)

You are performing a strict, independent, **read-only** pre-publish audit of the staged release package in `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/` and its companion receipt `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/spark_x26_v2_eval_receipt.json` (plus `tier1_decoder_check.json` and `r4_*.json` / `packed_*.json`).

## Audit Checklist (Verify Every Single Item From Primary Files!)
1. **Integrity & Determinism:**
   - Verify `SHA256SUMS` inside `tier2_cuda_metal_ih4/` if present (or compute exact SHA-256 of every file inside `tier2_cuda_metal_ih4/`).
   - Verify `r4_I_B.json`, `r4_I_O_B.json`, `r4_I_B_Werror.json` AND `packed_I_B.json`, `packed_I_O_B.json`, `packed_I_B_Werror.json` match byte-for-byte (3× R4 parity).
2. **Metrics & Receipt Consistency (Zero Fabricated Numbers):**
   - Cross-check EVERY headline metric in `spark_x26_v2_eval_receipt.json` for `BF16`, `Tier 1 LUT4`, and `Tier 2 IH-4`:
     - Payload bytes/GiB, Mean SQNR dB, PPL, Top-1 %, KL, Logit RMSE, Prefill/Decode tok/s, NVML avg power W, J/tok, tok/J, Wh, Peak VRAM MiB, post-exit VRAM MiB, NaN/Inf count.
   - Inspect ALL 9 generated text samples in `spark_x26_v2_eval_receipt.json` (3 prompts × 3 arms): verify Tier 2 `IH-4` produces coherent, non-looping math/code/prose outputs matching BF16 quality, and verify whether Tier 1 `LUT4` genuinely warrants `HOLD` (`+62.13%` PPL).
3. **Why-Peel Check on Tier 1 vs Tier 2 Divergence (`+62.13%` vs `+4.75%` PPL at identical `2.193 GiB`):**
   - Inspect per-layer/per-tensor SQNR in `spark_x26_v2_eval_receipt.json` (if present) to identify which projection(s) (e.g., `down_proj`, `o_proj`, `q_proj`, sigmoid gates, `embed_tokens`) drove Tier 1 `LUT4`'s `6.85` logit RMSE vs Tier 2 `IH-4`'s `0.519` logit RMSE!
4. **SOP-13 Hygiene & License Gate (Zero Leaks Before Public HF Upload):**
   - Confirm upstream license (`Apache-2.0`), upstream repo (`XHToken/Spark-X2.6-4B`) and exact pinned commit SHA (`12ccdad6047e5a42fc84915b73ec854b50b6cba5`).
   - Scan all text/JSON/MD files in `tier2_cuda_metal_ih4/` for: `/home/`, `/Users/`, secrets, internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`), or model/vendor audit leaks.
   - Check whether `README.md` or `LICENSE` is missing or needs updating before HF publish.

## Output Format
Return a concise structured audit verdict (<=40 lines) ending with ONE explicit tag:
- `AUDIT_VERDICT: PASS_TIER2_HOLD_TIER1` (ready for `apros 0/0` card + `publish_hf_artifact.sh` upload of Tier 2 ONLY)
- OR `AUDIT_VERDICT: BLOCKED` with exact blocking defects and line/file references.
