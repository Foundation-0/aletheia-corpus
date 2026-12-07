# BLIND_AUDIT_Q125_ARM2_VIBE

- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q125_ARM2_VIBE.json` (`sha256:44223c68eb304d94`)

All five files fully inspected (impedance_sp_quant.py 1933 lines, test file 226 lines, verdict, report, results 2623 lines). Audit below.

## Audit Checklist

**1. Exact-Q Oracle — PASS**
- Oracle functions (`sp_effective_resistance_q` :107, `sp_currents_and_sensitivities_q` :137, `solve_exact_q_kkt_waterfilling` :188, `run_exact_q_oracle` :282) use only `fractions.Fraction`/`int`; zero float ops inside oracle paths (costs built via `Fraction(lf.params, 1)` :352).
- Non-vacuous verification of series/parallel laws (`sp_laws_exact`, :296-304; R_par1=1, R_par2=4/3, R_total=16/3, independently recomputed by hand), Kirchhoff junction sums (:157, :322), Tellegen (`tellegen_sum == r_total` :327-329), exact Mobius finite-difference derivative (:334-341), Rayleigh monotonicity (:333), serial derivative ≡ 1 (:344-345), all 5 KKT conditions with exact-zero residuals (:247-258), plus comparative statics (`serial_gets_higher_bits`, `impedance_shift_monotone` :366-376). Test file adds brute-force feasible-perturbation optimality proof (test_arm2_impedance_quant.py:96-119) and nested-circuit law checks (:41-76).

**2. Matched-Budget Fairness & Zero Leakage — PASS**
- Single `SEEDS = (42, 137, 2026)` constant (:53) drives all Part A policies on the same trained net per seed; identical corpus splits (`train/val/test` from the same loader :449-452). All policies under identical `target_bpw` (4.0/3.0) with `payload_bpw ≤ target` enforced and gate-checked (:1618-1630); l1pin regime uses identical byte budget (`L1d − 1024`) for both B1_l1d_fisher and M_impedance_sp_l1pin (:1411-1413).
- Zero test leakage: Part A calibration strictly on `X_va[:1024]` val slice (:1365-1366) for Fisher (:1227-1240), SP weights (:1242-1265), and per-bit KL distortion (:1397-1407); test touched only inside `eval_policy`. Part B: Fisher and SP distortion on val only (:1552-1620), test only in `eval_alloc`; weight banks SHA-256-verified, read-only via `safe_read_bytes` with O_NOFOLLOW (:81-99, :536-560).

**3. R5 Falsification Control — PASS**
- `build_inverted_r5_allocation` (:470-498) inverts SP priority within the real budget, then runs through the genuine quantized forward + test evaluation (`eval_policy`/`eval_alloc`, no synthetic throws, no early masks). Measured collapse: KL ratios vs M_impedance_sp = 36.10 (Part A), 9.63 (M5), 17.92 (M6) in ARM2_VERDICT.json key_deltas, all cross-checked against ARM2_RESULTS.json.

**4. Programmatic Verdict & Numerical Fidelity — CONDITIONAL (2 P2 mismatches)**
- All 6 kill gates in `derive_verdict` (:1636-1760) are computed from measured metrics; no hardcoded `True`. Test suite re-derives verdict from on-disk ARM2_RESULTS.json and compares to ARM2_VERDICT.json plus SHA-256 binding (test:131-143). I recomputed every key_delta by hand from ARM2_RESULTS.json — all 13 match ARM2_VERDICT.json exactly. All Part A/Part B table cells (F1, NLL, KL, SQNR, bpw, serial/parallel bits, roofline ns) and all Exact-Q fractions match results. Two exceptions: `ARM2_REPORT.md:14` hardcodes "3,115 Test Theorems" (actual post-quarantine `n_test` = 3106 in ARM2_RESULTS.json) and `ARM2_REPORT.md:35` shows "50752+" in a "Max WS Bytes" column where the measured value is 52,144 B; both are hardcoded literals in `render_report_md` (impedance_sp_quant.py:1805 and :1829), not derived from results.

**5. Epistemic Honesty — PASS**
- `N0` tag with named prior art in both verdict and report. Roofline-vs-wall-time limitation explicitly disclosed: report note (ARM2_REPORT.md:31) states the model is compute-bound at `t_roof_ws_ns = 1875.8 ns` with only memory-transfer impedance crossing the L2→L1d cliff, and the verdict honestly records `part_a_l1pin_roof_speedup_vs_b0_3bit: 1.0` vs mem speedup 2.046. Part A (clean synthetic net trained on real corpus) vs Part B (read-only real S254 banks, M6 n_test=182 visible in results) limitations accurately scoped.

## DEFECTS:
1. [P2] ARM2_REPORT.md:14 (hardcoded literal at impedance_sp_quant.py:1805): "3,115 Test Theorems" does not match measured post-quarantine test set size `n_test: 3106` in ARM2_RESULTS.json (part_b_exported_banks.m5_lean_triage).
2. [P2] ARM2_REPORT.md:35 (hardcoded literal at impedance_sp_quant.py:1829): "Max WS Bytes = 50752+" for B0_uniform 3-bit; measured `total_working_set_bytes` = 52,144 in ARM2_RESULTS.json — the "max" cell is a stale literal, not the derived max.

## OVERALL VERDICT: CONDITIONAL

The scientific core is sound: exact rational oracle is float-free and non-vacuous, budgets/seeds/splits are matched with zero test leakage, R5 is a genuine pipeline control with catastrophic measured degradation, and all 6 kill gates plus all key deltas are programmatically derived and numerically consistent across the three artifacts. The verdict stands, but the report contains two hardcoded numbers that diverge from the measured results and should be regenerated from data.
