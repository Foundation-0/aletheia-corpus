# GPU Strike 2 & 3 Recon (read-only, 2025-12-27)

## 1. Moissanite-Labs/kernels WD-CSD state
- **main: ZERO wd_csd/wdcsd files** (git/trees/main?recursive=1). No bronze/sram/bank-map files on main.
- All WD-CSD work is in **open PRs**, newest first:
  - PR #56 `feat/wd-csd-v6` — v6 hybrid ball-box sparse decode + RTX 3080 results (latest RTX 3080 WD-CSD)
  - PR #54 `feat/wd-csd-v5-1-gqa-union` — v5.1 zero-matmul GQA-union decode
  - PR #49 `feat/wd-csd-triton-decode` — certified KV-pruning Triton decode v1-v3
  - PR #59/#57/#55 — M1 Max Metal v5/v5.1/v6 (not RTX 3080)
  - PR #63 `feat/banked-sram-gather-threshold` — bank-conflict gather threshold
  - PR #48 `feat/sm86-bronze-dial-v21`, #47 step0 calibration, #50 sm_86 bank maps
- **Latest shipped (open) WD-CSD: v6 (PR #56)**; nothing merged to main.
- Paper 7 SRAM width + Bronze Dial (23,31) bank map: NOT in kernels repo; local artifacts only:
  - Paper 7: `~/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/deliverable/` (PAPER7_ADAPTIVE_ERASURE_REPORT.md, Paper7Seam.lean)
  - Bronze Dial: `scratch/sprint_dec24/kernels_pr_bd21_stage/studies/sm86-bronze-dial-v21/` (BronzeDialQueueTheoremV21.lean, branchless_ptx_synth.hpp); bank-map PR body: `scratch/sprint_dec24/eim1_bare_chip_binary/PR_KERNELS_BANK_MAPS_BODY.md`
  - WD-CSD staging: `scratch/sprint_dec24/wd_csd_kernels_pr_stage/`, `org_prs_wd_csd_v6/`, `wd_csd_triton_decode/` (v5_gqa_union/, v5_1_gqa_union/)

## 2. Nemotron-3.5-Decision-8B-BF16 + SphereMap-v3 LUT4 + tensor-xray readiness
- Disk: **145 GiB free** on /home (952G total, 85% used).
- HF cache already has `models--nvidia--NVIDIA-Nemotron-3.5-Decision-8B-BF16` (Flagship #6 candidate present locally).
- `~/hf-releases/`: staged `dory-2.0-4b-spheremap-v3-lut4`, `gemma-4-e4b-it-spheremap-v3-lut4`, `Dory-2.0-4B-CrystalSpec-v2`; nemotron build scripts in `~/hf-releases/_build_scripts/` (build_nemotron_cascade3_r3080_gguf.sh, run_nemotron_stage2_pipeline.sh). No nemotron dir in hf-releases yet.
- SphereMap-v3 LUT4 scripts: `scratch/sprint_dec24/dory2_4b_lut4_rtx3080/` (build-lut.json, analyse.py), `scratch/sprint_dec24/gemma4_e4b_lut4_rtx3080/`, `civ_strike3_lut4_inversion/`; generators: `scratch/sprint_dec24/*_release/*_spheremap.py`.
- tensor-xray: `scratch/sprint_dec24/portal_dec26_tensorxray_llkv/tensor_xray_pr_work/` (src/tensor_xray, paper/TENSOR_XRAY_PAPER.md); PR body `PR_BODY_TENSOR_XRAY.md`.
- NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`): `scratch/overnight_wave_dec24/strike20_horizon_audit_gpu/audit/verify.py`, `scratch/sprint_dec24/strike1_ridge_rls/verify.py`; logger `scratch/brev_sm120_stage/nvml_power_logger.py`.
- `publish_hf_artifact.sh`: **NOT FOUND** under ~/Projects/expedition (full-depth search).
