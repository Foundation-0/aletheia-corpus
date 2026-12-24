All 14 files have now been read in full. Every numeric claim has been reconciled against the sealed receipts, and all McNemar p-values and drift ratios were independently recomputed. Audit report below.

---

# Adversarial Audit Report — PR #181 (`feat/siligoedel-v33-sleep-fwht`, `6e9f98b`)

## 1. Verdict

**PASS_WITH_NITS**

## 2. Severity Counts

`BLOCKER (B): 0 | MAJOR (M): 0 | MINOR (m): 0 | NIT (N): 3`

## 3. Files Inspected (full line coverage)

1. `PR_181_BODY.md` — 33/33 lines
2. `.github/workflows/verify-siligoedel-v33-sleep-fwht.yml` — 35/35
3. `studies/siligoedel-v33-sleep-fwht/SHA256SUMS` — 11/11
4. `studies/siligoedel-v33-sleep-fwht/check.sh` — 28/28
5. `studies/siligoedel-v33-sleep-fwht/STUDY.md` — 113/113
6. `studies/siligoedel-v33-sleep-fwht/PREREG_SILIGOEDEL_V33.json` — 123/123
7. `receipts/lean_eval_80_report.json` — 518/518
8. `verify_study_cpu.py` — 552/552
9. `siligoedel_v33_core.py` — 700/700
10. `grade_v33_receipts.py` — 739/739
11. `receipts/v33_cloud_receipt.json` — 1521/1521
12. `receipts/STAGE1_VERDICT.json` — 1932/1932
13. `run_v33_cloud_experiment.py` — 2263/2263
14. `siligoedel_v32b_core.py` — 4026/4026

## 4. McNemar & Ratio Verification (independently recomputed)

Formula: `p = min(1, 2 * Σ_{i=0}^{min(b,c)} C(b+c,i) / 2^(b+c))`

| Comparison | Discordant | Recomputed p | Documented | Match |
|---|---|---|---|---|
| Arm1 vs Arm0, Pass@4 | +6/−2 | 2·37/256 = **0.2890625** | 0.2891 / 0.2890625 | ✓ |
| Arm1 vs Arm0, Pass@1 | +3/−4 | 2·64/128 = **1.0** | 1.0 | ✓ |
| Arm1 vs Arm2, Pass@4 | +8/−0 | 2·1/256 = **0.0078125** | 0.0078125 | ✓ |
| Arm2 vs Arm1, Pass@1 | +15/−7 | 2·280600/2²² = **0.13380051** | 0.1338 | ✓ |
| Arm3 vs Arm1, Pass@1 | +15/−6 | 2·82160/2²¹ = **0.07835388** | 0.0784 | ✓ |
| Arm2 vs Arm3, Pass@4 | +1/−1 | 1.5 → **1.0** | 1.0 | ✓ |
| Arm2 vs Arm3, Pass@1 | +0/−1 | **1.0** | 1.0 | ✓ |

Subset containment verified directly from `solved_record_ids` in `lean_eval_80_report.json`: Arm2 ⊂ Arm1 and Arm3 ⊂ Arm1, each with exactly 8 excess in Arm1, union 41/80. All four summary counts (19/37/73, 18/41/75, 26/33/81, 27/33/81), per-module splits, error-code tallies (each summing to 320), diversity (3.825/3.8125/3.475/3.5125; dups 11/12/28/27; greedy len 361.74/347.09/184.43/182.7), Schmitt (38/7/0, 36/6/1, 116/22/2, 91/18/2), p6 (2/6 vs 4/6), NLL/KLD tables, cold-reload deltas (0.0; 52.89/52.92/52.69 s), NVML walls/tokens/throughput/power/energy, and hyperparameters all reconcile exactly with `v33_cloud_receipt.json` and `STAGE1_VERDICT.json`.

5-way validation ordering: 0.679859 < 0.680017 < 0.680379 < 0.680392 < 0.680565 — **exact match** to receipt `causal_controls_at_selected`. Drift ratios: 0.014802/0.000079 = **187.37×** (doc 187.4×); 0.001562/0.000007 = **223.1×**; 0.011933/0.000072 = **165.7×** (doc 166×); centered-vs-uncentered 0.000520/0.000209 = **2.49×** (doc 2.5×). Fold error 3.7253e-09 matches `r32_adapter_max_fold_err`. Grid max `max_dc_res` = 5.2042e-18 (rounds to the documented 5.20e-18).

## 5. Findings Table

| Sev | Location | Evidence | Finding |
|---|---|---|---|
| N | `run_v33_cloud_experiment.py:1339` | `# 1. Download live ahrazzle/SiliGoedel-V3.2@06726556 directly (PI Directive #70!)` | Internal-directive-style reference ("PI Directive #70") in a code comment; not covered by the verifier's hygiene regex (`verify_study_cpu.py:287-293`). No secret or path leak. |
| N | `STUDY.md:30` vs `receipts/v33_cloud_receipt.json` | STUDY.md claims job `6b1fa949cc12545d65692bf5` "5,765 s running, $4.0035" + aborted `6b1fa806...` "$0.0576", "$4.0611 total"; also "25.3 s of calibration" | Cloud job IDs, costs, and the 25.3 s accumulation figure appear in no sealed receipt (receipt only has `total_wall_seconds: 5743.02`, `selection_wall_seconds: 104.91`). Unverifiable from committed artifacts; not contradicted, but not receipt-backed. |
| N | `grade_v33_receipts.py:361` (`diversity_gate = p4 > p1`) | gate list in `PREREG_SILIGOEDEL_V33.json:106-119` has no such gate | One gate beyond the preregistered list is enforced (additive, not a relaxation; non-binding here since all candidate arms satisfy p4 > p1). Decision unaffected. |

All other categories: **None**. No bare `assert` in any Python file (enforced and AST-checked), strict 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` parity in both `check.sh` and the CI workflow, 12 fail-closed mutants + 12 grader selftests complete and fail-closed, WT-NREM Woodbury–Tikhonov and H₆₄ FWHT identities mathematically sound (exact-ℚ oracle in `verify_study_cpu.py`), `WEIGHTS=0`, no secrets/personal paths/branding, SPDX Apache-2.0 headers throughout.

## 6. Gate & Hygiene Summary

- **Release gate:** `PARTIAL_HOLD_V32_FLAGSHIP` with `go_publish_hf=false`, `winning_arm=null` in `STAGE1_VERDICT.json` — honestly enforced against every preregistered threshold (Arm 1 fails verified≥80 at 75/320, numina_masked NLL +0.000202 and pure_init_masked +0.000027 above ceilings, schmitt_fp=1 on `621d8559ab99b99d`; Arms 2/3 fail Pass@4≥41 at 33/80). Zero post-hoc relaxation. **PASS**
- **Verifier/mutants/3-mode parity:** complete, fail-closed, deterministic. **PASS**
- **NVML:** real 10 Hz sampling (7,825–7,904 samples, `nvml_hz` 9.99) per arm; verbatim energy disclaimer present in every arm record and at receipt top level. **PASS**
- **Public-repo hygiene:** clean except the three nits above. **PASS**