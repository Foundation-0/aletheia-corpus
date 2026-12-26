All 18 files are read. I cross-verified the arithmetic (token sums, percentage deltas, null ratios) by hand against the receipts. Here is the audit report.

# Independent Technical Audit — PR #177 Snapshot

## 1. Verdict Summary

**VERDICT: PASS_WITH_NITS**

| Blockers | Majors | Minors | Info |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 2 |

## 2. Files Inspected

All 18 manifest files read in full (large Python files read in 750-line slices, `modeling_siliquant_inkling2.py` 3,018 lines and `run_silinkling3_compound.py` 3,594 lines fully covered):

1. `PR_177_BODY.md` 2. `.github/workflows/silinkling-3-0-compound-ci.yml` 3. `studies/silinkling-3-0-compound/.gitignore` 4. `studies/silinkling-3-0-compound/SHA256SUMS` 5. `studies/silinkling-3-0-compound/STUDY.md` 6. `studies/silinkling-3-0-compound/check.sh` 7. `studies/silinkling-3-0-compound/preregistration.json` 8. `.../python/configuration_siliquant_inkling2.py` 9. `.../python/modeling_siliquant_inkling2.py` 10. `.../python/run_silinkling3_compound.py` 11. `.../python/test_mutants.py` 12. `.../python/verify_silinkling3_receipts.py` 13–18. all six `receipts/*.json`

## 3. Findings Table

| ID | Severity | File:Line | Evidence & Impact |
|---|---|---|---|
| F1 | Minor | `studies/silinkling-3-0-compound/STUDY.md` (Stage 1 intro paragraph) | Narrative says REM basis extracted with "`cal_leak_delta = 3.00e-8`". The receipt `stage0_v2_baseline.json` `rem_extraction` has no field named `cal_leak_delta`; the value `3e-08` is `max_orth_leak`. (`cal_leak_delta` exists in code as the re-extraction drift check, `run_silinkling3_compound.py` ~line 3105, threshold 1e-3.) Field-name imprecision in prose; underlying value is real and correct. |
| F2 | Info | `studies/silinkling-3-0-compound/STUDY.md` (Stage 2) vs receipts | Arm 4 (`v3_compound`) was never run as a live 20-prompt arm — no `stage2_arm_v3_compound.json` exists; evidence relies on the shadow monitor (`shadow_latched=['p12']` on `stage2_arm_v2_loop_rem.json`). The shadow-proxy substitution is disclosed in prose, and the harness code (`run_silinkling3_compound.py` `_merge_exact_subset_v3_summary`) supports it, but no full live Arm 4 receipt is sealed. |
| F3 | Info | `python/verify_silinkling3_receipts.py:106-170` (`recompute_fail_closed_gates`) | Offline re-derivation of Gate A omits `beats_compound_vs_spac` / `spac_default_on_safe` branches present in the runtime `evaluate_release_gates` (`run_silinkling3_compound.py` ~line 640). On the sealed data both paths independently yield `gate_a=False`, `gate_b=False`, and `test_mutants.py` M5a–c boundary-tests the simplified path; outcome parity holds, but the two gate implementations are not line-for-line identical. |

No blockers, no majors. Hygiene scan: zero secrets/tokens, zero `/home/<user>` paths (receipt writer even enforces `FORBIDDEN_RECEIPT_PATTERNS`), zero internal tracking IDs, zero binary weight files (`.gitignore` + `check.sh` step 5), zero TODO/FIXME, zero bare `assert` in all 5 Python files (all use `require`/`_require`).

## 4. Numerical, Gate, Conservation, NVML & Mutation Audit Summary

**(a) Numerical & claim parity — verified.** Parent `ahrazzle/SilInkling-2-Mini-FormA@5c3f5a3cbcacfecc98e491e77d762a510f211bb8`, sibling `ahrazzle/SilInkling-2.0@72792978f55a44b7625a73a808d2f6435db8736a` identical across preregistration, stage0, verdict. Conservation hashes match exactly (`router 8413cbd0a19b9a46…`, `packed d8e78f259a009d74…`, `loop e5809096f48bddeb…`); prereg SHA `40167d01…ae869` matches SHA256SUMS and every receipt's `preregistration_sha256`. Stage 0: `syndrome_rows_init=1448`, WT2 PPL 8.0434, DreamAmp 6.286531, AdvAmp 3.695837, concise 9/12, trap8 2/8 — all match. Stage 1: all six arms' KLD/DreamRed/AdvAmp/concise/trap8 match STUDY.md; ratios check out (DreamRed 1.7269/0.1768 = 9.77 ≈ 9.76x; AdvAmp 14.65%/2.79% = 5.25x); `dream_core_p3_over_p1` 0.806358 → 0.846325 matches. Stage 2: I re-summed all 20 per-prompt `n_tokens` per arm — 14,001 / 12,076 / 15,072 exactly; deltas −13.75% and +7.65% exact; 20/20, 18/20 (cutoffs p04@538 got 8≠12 peak 0.50767, p12@798 got 1≠30 peak 0.51255), 19/20 (p12 stall 2048, got 12≠30, peak 0.73531); token shifts p02 375→1049 (+179.7%), p04 970→982, p07 420→216, p13 1354→1124, p15 1889→1637, p16 1617→2042 (+26.3%); `shadow_latched=['p12']`, 0/4 clean FPR, 0 dwell violations; replay ablations −50.0%/−96.552% (baseline, 1 vs 2 vs 29) and −85.714%/−97.674% (loop_rem, 1 vs 7 vs 43) all arithmetically exact. NVML: all four GPU receipts carry `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `nvml_samples`, `nvml_wall_secs` plus the identical uncontrolled-variables disclaimer (matches `NVML_DISCLAIMER`, 10 Hz monitor).

**(b) Gates & conservation — verified honest.** Runtime `evaluate_release_gates` and offline `recompute_fail_closed_gates` both independently produce `gate_a_keep_loop_rem=False` (19/20 < 20/20 → `total_non_regression_ok=False`), `gate_b_ship_go=False` (fallback arm 18/20), sealed verdict `NO-GO` / `HELD_FAIL_CLOSED` with `shipped_eps=0.0` — no publication claimed. Conservation enforced at runtime (`require(router_sha_after == router_sha_before)`, packed-weight require, pre-Arm3 checks) and re-verified offline (64-hex checks + verdict `input_receipt_sha256` cross-hash of all 5 receipts); 0/24 routers and 0 packed experts modified. Disclosures of `index_add_` vs `index_copy_` scatter paths and the Arm 4 omission are present in STUDY.md.

**(c) Harness & mutants — verified.** `check.sh` runs 6 steps including 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical parity via `cmp` on both verifier and mutant suite; `SHA256SUMS` covers all 14 study artifacts; CI pins action SHAs, `permissions: contents: read`, `persist-credentials: false`, clean-tree check. All 7 mutants (M1 prereg SHA tamper, M2 item forgery + SHA re-seal, M3 forged GO, M4 delta-SHA tamper, M5 three gate boundary cases, M6 invalid thresholds, M7 AST assert scan + synthetic injection) are genuine, non-tautological kills — 7/7. Schmitt-PAC dwell theorem `D_min = ceil((0.50−0.26)/0.20) = 2` verified with exact `Fraction` arithmetic and exhaustive rational ascent; REM orthogonalisation (`orth_leak` 3e-08) and fail-closed `require` error handling confirmed in code.

## 5. Final Justification

Every quantitative claim in `PR_177_BODY.md` and `STUDY.md` traces to exact receipt fields, and I independently recomputed all headline ratios, token totals, and percentage deltas without discrepancy. The fail-closed `NO-GO` is genuine: both the runtime gate and the independent stdlib re-derivation reject both candidate stacks, conservation hashes are enforced at runtime and re-verified offline, and the mutation suite meaningfully kills tampered receipts. The only nits are one mislabeled field name in STUDY.md prose (F1) and two transparency notes (F2 Arm 4 shadow-proxy substitution, F3 non-identical gate re-derivation) — none affect the verdict's validity. **PASS_WITH_NITS**.
