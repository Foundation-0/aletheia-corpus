I have completed the audit. Here is the structured result.

ZERO-TRUST AUDIT — Round 05 bundle (./), single read-only auditor

Verification performed (read-only): full reads of README.md, INDEX.md, PREREGISTRATION.md, REPORT.md, results.json, verify.py, test_round5.py; targeted <=500-line slices of modal_round5_h200.py (algebra/quantizers, Arm A/B eval, Triton kernels, NVML monitor, gate evaluator, CPU selftest) and round5_modal_raw.json (provenance, arm boundaries, parity block, NVML records, kill_gates). Ran `verify.py --test --require-top-docs` with `-B`/`PYTHONDONTWRITEBYTECODE=1` and NO `--build`: status PASS, 50/50 negative controls, 4/7 PROMOTE (G1,G3,G4,G7) / 3 FALSIFIED (G2,G5,G6), all cross-doc parity verified. No files created/edited/deleted; no subagents, no network.

Confirmed clean (no findings):
- Arm A operators/quantizers match PREREGISTRATION.md: D*=sigma^1/4 * w_rms^-1/2 (modal:592), S14/S12/Id, U_64=(1/2)H4⊗(1/4)Had.16.3 (modal:444, ortho/involutive checks 447-450), NVFP4_g16/g64 (474-502), INT4_g64 (505-515); R5 wrong-inv = U_64^T (modal:621) genuinely collapses (0.685-0.764 L2). rel_out_l2/SQNR (625-638) match prereg 2.1; IEEE FP32 matmul + FP64 accumulation (L1697, L627).
- Arm B: cal_selected_map = argmin over cal_rel_out_l2 ONLY (modal:748) → zero eval leakage; oracle labeled CEILING_LEAKAGE_DIAGNOSTIC_ONLY (modal:867); 100-perm deterministic null (816-827); disjoint prompt SHAs pinned (verify:283,289).
- Arm C: ieee FP32-out kernel (1100-1103) vs BF16-IO (1165-1168); dyadic ortho errors 0.0 (raw:16922-16926); ABBABAAB linear/quad diffs 0 (raw:16929-16937); 32 NVML records, throttle_mask_or only 0 or 0x4 (grep: 22x0, 10x4), poll_fail/thr_fail all 0, poll_ok==sample_count and thr_ok==sample_count guarded (verify:209,212).
- Both `evaluate_kill_gates` (modal:1732-1911) and `verify_and_derive_results` (verify:645-765) re-derive G1..G7 identically -> 4/7, matching raw:18229-18255 and results.json:1221-1234. No silent waiver (G2/G5/G6 honestly FALSIFIED on the exact edge clauses).
- Range qualification: README.md:41 "27/27 (-7.8%..-44.2% all-27; D^*+U_64 -12.4%..-44.2%)", INDEX.md:5 identical, INDEX.md:14 "(-12.4%..-44.2% vs Id for D^*+U_64; -7.8%..-44.2% across all 27 D^* cells)", REPORT.md:15 "-12.4% to -44.2% vs Id for D^*+U_64 (-7.8% to -44.2% across all 27 D^* cells ...)" — ZERO unqualified misattribution. All headline numbers ($0.2326, 184.48 s, 32.00 MiB, 139.81 GiB, 3.1712x/3.1014x, 1.3884x/1.3835x, 2,128.58/2,393.98 GB/s, 43.62 dB/+5.77 dB, 189/189, 171/189, 174/189 92.1%, 32/32, 10/32 SW_POWER_CAP=0x4) agree across the four docs and results.json.
- Strict-JSON weaknesses all guarded and exercised: dup keys, NaN/Infinity, 1e999, 1e-999, -0.0, CRLF, bool/int (verify:134-179,142-155; R5-01..07). Provenance/hardware/HF-ID/shape, Arm B diagnostics (ties/losses/wins_vs_d_star_u64/selected_op_counts/primary_perm_map/primary_perm_mean_eval_rel_out_l2), NVML sums/physics all checked (verify:308,323,470-492,209-235). test_round5.py INDEX_UNQUALIFIED_RANGE / README_UNQUALIFIED_RANGE / Arm B / NVML / provenance tampers and test_08/test_09 are non-vacuous (test_09 expects 50 controls, matching verifier output).

FINDINGS

P0 (Critical): none. No fabricated/impossible metric, no eval leakage, no math/kernel correctness bug, no silent preregistration/gate waiver, no fatal parity failure.

P1 (Significant): none. No unqualified range misattribution, no active misleading claim, no material cross-doc/raw discrepancy, no exploitable missing guard.

P2 (Minor, non-blocking):

[P2-1] Frozen-prereg vs runner R5 bug-trap description. PREREGISTRATION.md:62 "applies U_64 instead of U_64^T as inverse" vs modal_round5_h200.py:621 `inv_m = u64_t if wrong_inv else u64_f32` (wrong inverse = U_64^T). Mechanism: reversed parenthetical in the SHA-locked prereg. Impact: cosmetic only — either reading yields a wrong-inverse collapse, G1(c) holds; fully disclosed as REPORT.md:38 "Preregistration Erratum (P2-1)". Not a goal-post move.

[P2-2] Shuffled-null seed / primary-permutation prereg-vs-impl nuance. PREREGISTRATION.md:70 "seed = 20260501 + cell_idx" plus a distinct "primary deterministic permutation", vs modal_round5_h200.py:811 `cell_seed = 20260501 + model_idx*100 + q_idx*10` and 816-823 where the primary = first draw (p_i=0) of the same 100-perm RNG; verify.py:440 uses the identical 2-D seed. Mechanism: linear "cell_idx" shorthand differs from 2-D seed; primary not separately seeded. Impact: none on any gate (null degrades 8/8 non-degenerate cells independent of seed); disclosed REPORT.md:84; deterministic and verifier-re-derived.

[P2-3] NVML transparency + hardware nominal-vs-measured. verify.py:198-204 "persists trapezoidal summary totals rather than raw per-sample (t,W) traces ... enforce internal arithmetic consistency rather than independent raw-sample re-integration" (echoed REPORT.md:118). PREREGISTRATION.md:15 "141 GiB HBM3e" (nominal) vs raw:9 / results.json:1218 / REPORT.md:3 "139.81 GiB" (CUDA-measured). Mechanism: summary-only telemetry; spec-sheet nominal. Impact: verifier can check energy_joules≈P·t, tok_per_j, joules_per_step, gb_per_j (verify:230-235) but cannot re-integrate raw samples; 141 vs 139.81 GiB is benign. Disclosed; no metric depends on it.

[P2-4] Documented runner-vs-frozen-JSON reproducibility drift. REPORT.md:119 "unfused torch.matmul baselines allocated fresh output tensors vs pre-allocated out= on fused kernels and geomean_speedup_x aggregated 4-decimal rounded speedup_x ... modal_round5_h200.py has been updated to pre-allocate unfused out= buffers and aggregate unrounded ratios on future runs" (modal:1487 `out=out_bf16_unfused.view(-1,64)`, modal:1530 `exact_sp = statistics.mean(...)/...`). Mechanism: post-hoc runner fix; frozen raw immutable. Impact: re-running the current runner will not reproduce round5_modal_raw.json byte-for-byte; test_round5.py:645-648 only source-string-checks the fix (`assertIn`), not behavioral equivalence. Disclosed as P2-4/P2-5.

[P2-5] Verifier/test hardening gaps (no active defect). (a) The exact qualified-range string is enforced only for the Progression Chain (verify:1289-1298) and the README line (verify:1366-1375); REPORT.md:15 and INDEX.md:14 are checked only for numeric-string presence (verify:1225-1230, 1325-1326), so a future label swap there would evade the guard — current text is correct. (b) verify:480-492 compares raw `ties_vs_id`/`losses_vs_id`/`n_distinct_selected_ops` with `==` rather than `_is_int`; JSON `false` aliases to `0` for the 0-valued tie/loss counts and `true` to `1` for n_distinct=1 — latent bool/int aliasing, caught for any single-file edit by the raw_sha→results.json→REPORT.md chain. (c) `parity.check_shape` [512,1024] (raw:16940) and `kill_gates.promoted_count` (verify:765, `==` not `_is_int`) carry no type/value guard. Impact: test-coverage hardening only; `_is_int` (verify:115) correctly guards the material integer fields, and all listed strict-JSON weaknesses are handled.

COUNTS: P0=0 | P1=0 | P2=5
VERDICT: PASS

session_id: local-f74c72ddd9e0d1f634e31cfefb2e7ca760778a88ec5519c7292a7078526ee2d0
