# Track S179 Stage-1 Report — `EXP-Q73a/b/c` + Amendment-1 `EXP-Q73d` (Live RTX 3080)

- **Parent prereg (unmutated):** `PREREG_W22_LORA_A16_TOMOGRAPHY.json` `65c0a1a0a7d07b84...`
- **Amendment-1:** `PREREG_W22_LORA_A16_AMEND1.json` `8b523cd670d73d17...` registered `2026-11-27T08:58:57Z` (before all GPU phases: p1 `2026-11-27T09:10:14Z`, p2 `2026-11-27T09:16:56Z`, p3 `2026-11-27T09:22:39Z`)
- **Verdict payload:** `981d31e60dab91f1...`; energy `UNCONTROLLED_LAPTOP_NOT_CLAIMED`; `WEIGHTS=0` in expedition; `0 B` backprop.
- **Mechanism attribution (programmatic decision matrix):** **`NO_PREREGISTERED_MECHANISM_OUTCOME_MATCHED`**; overall: **`NO_PREREGISTERED_MECHANISM_OUTCOME_MATCHED`**

## 1. Gate verdicts (Law-4, strictly programmatic)

| Gate | Verdict |
|---|---|
| `KG-Q73a` | **`FALSIFIED`** |
| `KG-Q73b` | **`INCONCLUSIVE`** |
| `KG-Q73c-VORONOI` | **`FALSIFIED`** |
| `KG-Q73c-BLOCKH4` | **`CONFIRMED`** |
| `KG-Q73d-ZS-HEAL` | **`INCONCLUSIVE`** |
| `KG-Q73d-ES` | **`FALSIFIED`** |

## 2. Bases (zero-shot)

| Base | Pass@1 | GT NLL | WT2 NLL |
|---|---:|---:|---:|
| `B0_A16` | 7.03% | 0.5341 | 2.6423 |
| `B0_A16_p2_parity` | 7.03% | 0.5341 | 2.6423 |
| `B0_Dense` | 6.25% | 0.5361 | 2.6268 |
| `B0_RTN45` | 5.47% | 0.5505 | 2.6980 |
| `D0a_ZS_SVD4_Mid13` | 7.81% | 0.5345 | 2.6412 |
| `D0b_ZS_SVD4_All22` | 7.81% | 0.5347 | 2.6410 |

## 3. Trained arms (3 seeds 1751-1753, identical S175d ES protocol, eta=0.002)

| Arm | seed GT NLL | mean GT | gain vs own base | Pass@1 | WT2 | WT2 drift | pKL | acc | evals<= |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B2_A16_MidStack` | 0.4750/0.4821/0.4687 | 0.4753 | +0.0588 | 9.11% | 2.6757 | +0.0335 | 0.0231 | 4.00 | 53 |
| `B3_A16_EdgeOnly_14L` | 0.4911/0.4847/0.5073 | 0.4944 | +0.0397 | 8.85% | 2.6989 | +0.0566 | 0.0258 | 4.00 | 53 |
| `B4_A16_InvCurvature_28L` | 0.4974/0.4647/0.4846 | 0.4822 | +0.0519 | 8.33% | 2.7033 | +0.0610 | 0.0343 | 3.67 | 54 |
| `C1_A16_InLoop_PIWL_14L` | 0.4761/0.4804/0.4661 | 0.4742 | +0.0599 | 9.11% | 2.6759 | +0.0336 | 0.0247 | 4.00 | 58 |
| `D1_SVDInit_MidStack_ES` | 0.4770/0.4850/0.4560 | 0.4727 | +0.0614 | 10.16% | 2.6738 | +0.0315 | 0.0232 | 4.00 | 53 |
| `A1_Dense_MidStack` | 0.4761/0.4844/0.4674 | 0.4759 | +0.0602 | 8.59% | 2.6629 | +0.0360 | 0.0221 | 4.00 | 53 |
| `C2_RTN45_Unrot_MidStack` | 0.4844/0.4911/0.4865 | 0.4873 | +0.0632 | 8.33% | 2.7351 | +0.0370 | 0.0197 | 4.00 | 53 |
| `B1_Uniform_28L` (pinned S175d, primary) | 0.5015/0.4878/0.5014 | 0.4969 | +0.0372 | 7.55% | n/a | +0.0768 | 0.0395 | n/a | n/a |

## 4. Residual tomography `cos(dW_l, E_l)`, `E_l = W_BF16 - W_A16` (FP32, exact)

| Arm / matrix set | n | mean cos(dW,E) | mean cos null | p_perm (1-sided) | Spearman vs cos_max_r4 | proj4 frac | healing frac | needle cos |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B2_A16_MidStack` | 56 | +0.00016 | -0.00009 | 0.0196 | +0.276 | +0.0021 | -6.003130 | +0.0004 |
| `A1_Dense_MidStack_vs_E_A16_control` | 56 | +0.00014 | -0.00007 | 0.0284 | +0.259 | +0.0022 | -6.003236 | +0.0005 |
| `B3_A16_EdgeOnly_14L_edge` | 56 | +0.00002 | -0.00008 | 0.1993 | +0.061 | +0.0020 | -5.612799 | +0.0002 |
| `B4_A16_InvCurvature_28L_mid` | 56 | +0.00020 | -0.00000 | 0.0466 | +0.198 | +0.0021 | -7.594800 | +0.0004 |
| `B4_A16_InvCurvature_28L_edge` | 56 | -0.00004 | -0.00011 | 0.2935 | -0.229 | +0.0020 | -3.274042 | -0.0000 |
| `C1_A16_InLoop_PIWL_14L_effective` | 56 | +0.00001 | -0.00004 | 0.4511 | -0.092 | +0.0059 | -6.473250 | -0.0003 |
| `D1_SVDInit_MidStack_ES_total` | 56 | +0.07896 | -0.00004 | 5e-05 | +0.632 | +0.1020 | -5.864891 | +0.3395 |
| `C2_RTN45_vs_E_RTN45_own` | 56 | -0.00008 | +0.00002 | 0.7802 | -0.257 | +0.0021 | -3.330300 | -0.0003 |
| `C2_RTN45_vs_E_A16` | 56 | +0.00008 | +0.00002 | 0.3302 | +0.173 | +0.0022 | -5.998811 | +0.0004 |

- cos_max_r4 live-vs-pinned CPU prep parity: max |Δ| = 6.40e-07 (ok=True).

## 5. Per-gate evidence

- **`EXP-Q73a` (H-QERR) -> `FALSIFIED`**: excess gain B2-A1 = -0.0013 (need >= +0.015: no); B0 GT gap A16-Dense = 0.0000, closure frac = n/a (>= 50%: no); cos >= 0.05: no; p < 0.01: no; rho >= 0.30: no. Falsifier: A1 >= 85% of B2 (or within 0.010): yes; cos < 0.02: yes.
- **`EXP-Q73b` (H-SNR-LAMINAR) -> `INCONCLUSIVE`** (reading-sensitive: no; sensitivity reading -> `INCONCLUSIVE`): per-seed GT(B3)-GT(B2) = +0.0161, +0.0026, +0.0386 (strict 3/3 >= 0.015: no); WT2(B3) > WT2(B2)+0.015: yes; B4 drift <= 0.055: no; B4 gain > B1 (0.0372): yes; PURE-DP: no; falsifier B3>=B2: no; falsifier B4<B1: no.
- **`EXP-Q73c` (H-VORONOI-DECOUPLE) -> Voronoi `FALSIFIED`, Block-H4 `CONFIRMED`**: C1 retention of B2 gain = +1.018; final integer flip frac (L10..23) = 5.752e-01 over 12 commits; B0_A16 beats B0_RTN45 (WT2 & GT): yes; B2 beats C2: yes; C2 dominates B2: no.
- **`EXP-Q73d` (Amendment-1 SVD residual init) -> zero-shot `INCONCLUSIVE` (D0b reported `INCONCLUSIVE`), post-ES `FALSIFIED`**: mean GT(D1)-GT(B2) = -0.0026, seeds D1 better = 1/3, WT2(D1)-WT2(B2) = -0.0020; D0a heals +0.070 of the WT2 A16->Dense gap and n/a of the GT gap; additivity ratio = n/a.

## 6. Item-level paired tests (128 test items, seed-mean, seeded bootstrap)

| Contrast | mean diff | 95% CI | p_perm 2-sided |
|---|---:|---|---:|
| `B2_minus_A1_gain_excess` | -0.0013 | [-0.0055, +0.0028] | 0.5289 |
| `B3_minus_B2_gt` | +0.0191 | [+0.0113, +0.0270] | 0.0001 |
| `B2_minus_C1_gt` | -0.0011 | [-0.0042, +0.0022] | 0.5187 |
| `C2_minus_B2_gt` | +0.0121 | [+0.0044, +0.0199] | 0.0036 |
| `B2_minus_D1_gt` | +0.0026 | [-0.0028, +0.0079] | 0.3523 |
| `B0_minus_D0a_gt` | -0.0004 | [-0.0025, +0.0017] | 0.7278 |

## 7. Governance, replication, parity

- `p1`: wall 390.8 s (<= 720: yes), torch peak 5208 MiB, nvidia-smi sampled peak 5437 MiB (< 6656: yes).
- `p2`: wall 271.2 s (<= 720: yes), torch peak 5422 MiB, nvidia-smi sampled peak 5651 MiB (< 6656: yes).
- `p3`: wall 268.9 s (<= 720: yes), torch peak 4430 MiB, nvidia-smi sampled peak 4659 MiB (< 6656: yes).
- Total GPU wall across 3 invocations: 931.0 s (15.52 min); the 12-min cap is per invocation (parent `max_wall_clock_min_per_run`, Amendment-1 B).
- SECDED: total 0 syndromes (shipped buffers pre/post, residual provider decodes, every C1 committed lattice point). Lattice decode of shipped weights: 0 mismatches over 4,816,896 blocks; dequant replica max |Δ| = 0.0.
- S175d B2 replication (per-seed |Δ| <= 0.005): 1751: +0.0000, 1752: +0.0000, 1753: +0.0000 -> pass=yes.
- B0_A16 cross-invocation parity GT(P2)-GT(P1) = +0.000000 (tol 0.002, flag=None).
- Disclosed pre-data errata (Amendment-1 A): S175d script sha one-char transcription in parent (verified actual = S175d self-recorded sha); receipt path root; B1 3-seed values recomputed from the pinned verdict (parent numbers used as sensitivity reading); 13 (not 12) mid-stack needles under the parent's cos >= 0.45 rule.
- Synthetic data: none. All arms run on the real cached Qwen2.5-1.5B BF16 snapshot, the shipped SiliQuant A16 release, and real un-rotated RTN-4.5 of the same BF16 weights.

