# BLINDED AUDIT VERDICT R2 — Spark-X2.6-4B SphereMap-v2 (SOP-13 pre-publish gate)
Scope: `tier2_cuda_metal_ih4/` + `spark_x26_v2_eval_receipt.json`. ZERO-EDIT; no release file modified (mtimes unchanged). Large blobs verified only via `sha256sum -c`.

## 1. Integrity & determinism
- `sha256sum -c SHA256SUMS` (tier2): **16/16 OK**, exit 0; covers all 16 payload files.
- Determinism: all 6 files (`r4_I_B`, `r4_I_O_B`, `r4_I_B_Werror`, `packed_I_B`, `packed_I_O_B`, `packed_I_B_Werror`) byte-identical, sha256 `ff32ebd7…34aa` = receipt `r4_sha256`.
## 2. Receipt verification (top-level == per-tier `eval_nvml_receipt.json` == `quant_manifest.json`: ALL MATCH)
| Metric | BF16 | Tier1 LUT4 | Tier2 IH-4 |
|---|---|---|---|
| Payload B (GiB) | 8,224,158,720 (7.659) | 2,354,754,592 (2.193) | 2,354,754,560 (2.193) |
| Mean SQNR dB | — | 20.44 (w4 20.30) | 22.47 (w4 22.35) |
| PPL (244 tok) | 40.255 | 65.268 (+62.13%) | 42.166 (+4.75%) |
| Top-1 % / KL / LogitRMSE | — | 60.25 / 0.4041 / 6.846 | 84.02 / 0.0715 / 0.519 |
| Prefill / decode tok/s | 45.96 / 3.53 | 114.08 / 10.47 | 125.09 / 9.96 |
| NVML W / J-per-tok / tok-per-J / Wh | 37.70 / 10.68 / 0.0937 / 0.1423 | 76.86 / 7.43 / 0.1346 / 0.0990 | 78.03 / 7.86 / 0.1273 / 0.1047 |
| Peak VRAM MiB alloc/board | 5879.6 / 6423.2 | 2333.0 / 2877.2 | 2333.0 / 2877.2 |
| post_exit_vram_mib / NaN / Inf | 2 / 0 / 0 | 2 / 0 / 0 | 2 / 0 / 0 |
Completions (3 prompts x 3 arms): Tier2 math+code **byte-identical to BF16**, prose coherent; all sanity gates pass, no triple-repeat. Tier1 prose diverges incoherently ("tide had risen to the top of the tower") vs BF16 — HOLD warranted.
## 3. Outlier root cause (bottom-5 SQNR)
- Tier1 (rotate_down=**False**): 17.97 `L35.down_proj`, 19.57 `L15.down_proj`, 19.67 `L34.down_proj`, 19.68 `L5.down_proj`, 19.82 `L16.down_proj`; down_proj mean 19.95 dB vs ~20.39 others — unrotated `down_proj` is the sole outlier family.
- Tier2 (rotate_down=**True**): 22.341 `L24.down_proj`, 22.342 `L15.out_proj`, 22.343 `L22.out_proj`, 22.344 `L21.out_proj`, 22.344 `L21.q_k_v_proj`; all 180 w4 tensors within 22.341–22.367 dB. Rotation eliminates the outlier.
## 4. Hygiene & license
- 13 listed files scanned in BOTH tiers: **0 hits** for `/home/`, `/Users/`, secrets, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`; broader vendor/audit/TODO scan clean (only benign "spheremap" self-refs).
- `model.safetensors` mode **600** both tiers; all others 644; no anomalous modes. LICENSE Apache-2.0; commit `12ccdad6047e5a42fc84915b73ec854b50b6cba5` pinned consistently in NOTICE, `spark_spheremap.py`, manifests, receipts; receipt `model_sha256` matches SHA256SUMS both tiers.

## 5. Fix before publish
- None blocking for Tier 2. Tier 1 stays HOLD on quality (not hygiene): do not publish `tier1_ane_sm86`.

AUDIT_VERDICT: PASS_TIER2_HOLD_TIER1
