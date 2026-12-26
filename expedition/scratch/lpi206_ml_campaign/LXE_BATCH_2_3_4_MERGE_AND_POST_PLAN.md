# `lxe/inference-optimization` Follow-Up PR Plan — Batches 2, 3 & 4 (Saved for Team Review & Merge)

Status: **SAVED / AWAITING ORG PR MERGES** (Batch 1 is already LIVE & MERGEABLE at https://github.com/lxe/inference-optimization/pull/25).
Once your team reviews and merges the `Moissanite-Labs` PRs below (and notifies us), we will draft, test (`link-references.mjs`, `npm test`, `npm run build`), `apros`-polish, and open the corresponding CC0 PRs against `lxe/inference-optimization` citing the permanent merged commits on `main`.

Source audit: `scratch/lpi206_ml_campaign/REPORT_W12D_MOISSANITE_TO_LXE_RETROACTIVE.md` · `RECEIPT_W12D_MOISSANITE_LXE.md`.

> Naming note (W18-R2, LPI-218): `Moissanite-Labs/siliquant` is now `Moissanite-Labs/quant` and `Moissanite-Labs/silikernels` is now `Moissanite-Labs/kernels`; the links below still redirect. Full audit: `scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json`.

---

## Batch 2 — CPU Packed Lattice Quantization (2 entries)
| # | Classification | Target `lxe` Path | Technique & Headline Metric | Org PR to Review & Merge | Required Scope / Caveat Notes |
|---|---|---|---|---|---|
| 1 | `NET_NEW_ENTRY` | `techniques/cpu-kernels/` (new entry) | **Zero-LUT E8 glue-code packed CPU dot** — PPL `40.38288` vs. `55.29721` | https://github.com/Moissanite-Labs/siliquant/pull/149 | Keep model size, exact benchmark scope, and BF16 rounding explicitly documented; review against `ggml-iq-codebook-expert-kernels.md`. |
| 2 | `UPGRADE_EXISTING_ENTRY` | `techniques/gemm-gemv/hadamard-in-register-gemv-input.md` | **Packed E8Y shared-input CPU GEMV** — `1.59–1.72×` resident BF16 CPU | https://github.com/Moissanite-Labs/siliquant/pull/151 | Include packed-CPU measurement and BF16 rounding caveat explicitly. |

---

## Batch 3 — KV Precision & RoPE Bias Factorization (2 entries)
| # | Classification | Target `lxe` Path | Technique & Headline Metric | Org PR to Review & Merge | Required Scope / Caveat Notes |
|---|---|---|---|---|---|
| 3 | `NET_NEW_ENTRY` | `techniques/kv-cache/` (new entry) | **Static key-bias separation through RoPE** $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$ — PPL `21,926.249 → 14.242` (BF16 `10.303`) | https://github.com/Moissanite-Labs/siliquant/pull/142 | Keep synthetic vs. real-model evidence strictly separated. |
| 4 | `UPGRADE_EXISTING_ENTRY` | `techniques/kv-cache/hadamard-q4-and-k8v4-kv-formats.md` | **Rotated asymmetric K8V4 + FWHT on Blackwell** — `2.204–2.309×` BF16 long-context attention + measured counterexamples | https://github.com/Moissanite-Labs/silikernels/pull/38 | Include key rotation, FP4 context, and measured counterexamples; separate synthetic vs. real-model findings. |

---

## Batch 4 — Calibration, Scale Refit & Execution Crossovers (3 entries)
| # | Classification | Target `lxe` Path | Technique & Headline Metric | Org PR to Review & Merge | Required Scope / Caveat Notes |
|---|---|---|---|---|---|
| 5 | `UPGRADE_EXISTING_ENTRY` | `techniques/quant-calibration/hessian-damping-ldlq-calibration-transfer.md` | **Trace-scaled ridge `PC-WSC` standard `Q4_K` GGUF export** — PPL `12.4370` vs. RTN `13.0963` (stock imatrix `12.3454`) | https://github.com/Moissanite-Labs/siliquant/pull/153 | Include explicit stock-imatrix comparison and standard-decoder context. |
| 6 | `UPGRADE_EXISTING_ENTRY` | `techniques/gemm-gemv/hadamard-in-register-gemv-input.md` | **Blackwell dual-projection input reuse & batch crossover** — `2.42–2.84×` BF16 at `B=1` + negative batch/controller limits | https://github.com/Moissanite-Labs/silikernels/pull/35 & https://github.com/Moissanite-Labs/silikernels/pull/36 | Apply sequentially after Batch 2 (same target file) or fold into Batch 2; include `#36`'s negative batch/controller results (`<4%` overhead gate miss). |
| 7 | `UPGRADE_EXISTING_ENTRY` | `techniques/quant-calibration/hessian-weighted-group-scale-refit.md` | **Sub-2-bit E15 Hadamard + LDLQ + row-scale refit** — `179.57` PPL vs. FP32 `37.89682` | https://github.com/Moissanite-Labs/silikernels/pull/27 | Explicitly document reused-holdout caveat and cross-link the damping calibration entry. |

---

## Team Merge Checklist (7 PRs + `#36` negative-control reference)
- [ ] `Moissanite-Labs/siliquant#149` (Zero-LUT E8 glue-code CPU dot)
- [ ] `Moissanite-Labs/siliquant#151` (Packed E8Y shared-input CPU GEMV)
- [ ] `Moissanite-Labs/siliquant#142` (RoPE key-bias separation)
- [ ] `Moissanite-Labs/siliquant#153` (PC-WSC standard `Q4_K` GGUF export)
- [ ] `Moissanite-Labs/silikernels#38` (Rotated asymmetric K8V4 + FWHT on Blackwell)
- [ ] `Moissanite-Labs/silikernels#35` (Blackwell dual-projection input reuse) + `#36` (negative crossover/controller boundary)
- [ ] `Moissanite-Labs/silikernels#27` (Sub-2-bit E15 Hadamard + LDLQ + row-scale refit)

*(Next queued: dedicated full-pagination `Moissanite-Labs/weft` sweep via `opencode/subq-savant-1.4-free` to populate Batch 5+ candidates!)*
