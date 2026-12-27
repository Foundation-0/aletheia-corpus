# Staging Receipt: Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 (R1 audit fixes)

Target: `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/`
Date: 2026-12-27

## R1 audit fixes (all 10)
1. Deleted stale `eval_nvml_receipt.json` (superseded R2 unfused HOLD receipt).
2. W4 SQNR mean corrected to 22.35 dB (154-matrix mean from `w4_mean_sqnr_db`).
3. Parity batch scope corrected to m = 1, 2, 3, 4 (620 = 155 x 4 cases).
4. GPU materialization claim aligned with `nanbeige_spheremap.py:316-332` (fused GEMV only for m <= 4 CUDA eval; tiled BF16 fallback otherwise).
5. HOLD verdict and `failed_gates: ["numerical"]` explicitly disclosed with worst q_proj case.
6. All README metrics backed by committed JSON receipts; no unsupported Layer-0 latency claims.
7. Byte size phrasing split: file size 2,725,863,928 vs payload 2,725,804,032 bytes.
8. VRAM peak split: decode-window NVML 3,293/7,355 MiB vs run-level 3,329/7,365 MiB.
9. BF16 vs W8 phrasing corrected: 45 norms in BF16, 2 untied tables as W8 (I8+F16).
10. Reseal and gate verify below.

## Contents
- Files (excl. SHA256SUMS): 16; SHA256SUMS entries: 16 (sorted); `sha256sum -c`: 16/16 OK
- `model.safetensors` SHA-256: `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f` (unchanged)
- `nanbeige_spheremap.py` SHA-256: `cdc7d28d7f1e53fe07e39989213511f06f8d455ed4cb97c645eeceec47a0e32f` (unchanged)

## Gates
- apros prose gate (`--dupes --strict`): APROS=0/0
- Publish dry-run: DRY_RUN_EXIT=0, DRY_RUN_COMPLETE=PASS
- SHA256SUMS: 16/16 OK

## Status
R1_FIXES_COMPLETE_AWAITING_UPLOAD
