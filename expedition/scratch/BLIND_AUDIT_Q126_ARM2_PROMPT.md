You are an independent adversarial scientific & code auditor performing a blinded verification review.
Use ONLY `read_file` (NEVER invoke bash or shell commands). Read all files below in parallel batches so you inspect ALL code, C11 kernel, tests, verdicts, and report thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/exact_q_hil_oracle.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/hil_silicon_engine.c
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/run_arm2_hil_physarum.py
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/test_arm2_hil_physarum.py
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/ARM2_VERDICT.json
6. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/ARM2_REPORT.md
(And inspect key sections of [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm2_hil_physarum/ARM2_RESULTS.json to verify exact numerical parity.)

Audit checklist (report PASS/FAIL per item with exact file:line citations):
1. Exact-Q Pareto-Cliff Oracle: Strictly `fractions.Fraction`/`int`, zero float contamination, zero bare `assert`s, non-vacuous FLOP-vs-L1d Pareto cliff, SIMD inversion, and trace-conservation proofs?
2. Live C11 AVX2 Silicon Engine & Zero Hints: Genuine AVX2 INT8/INT4/Q2LUT/Q1XNOR kernels with scalar parity (`diff == 0`)? Does `M_hil_physarum_es` receive ZERO explicit `L1d = 48 KiB` or `mod-32` hints in its objective (purely `Task_NLL + lambda * Real_Measured_Silicon_ns`)?
3. Strictly Matched Budget & Zero Leakage: Does `BudgetedObjective` count 100% of forward + timing evaluations (including `x0`, verified by spy test — ZERO unbudgeted evals)? Strict train/test separation on M5 3,106 test theorems across all 5 seeds?
4. R5 Falsification Controls: Are `R5_inverted_conductance` and `R5_shuffled_latency` domain-valid runs through the real HIL optimizer proving physical silicon feedback is causal?
5. Programmatic Verdict, Report Fidelity & Law-4 Honesty: All 7 kill gates derived programmatically (zero self-certifying booleans)? Every number in `ARM2_REPORT.md` & docstrings consistent with `ARM2_RESULTS.json` & `ARM2_VERDICT.json`? Flag if novelty tag claims `N1` without full prior-art verification (should be `N0` unless full-text prior-art verified).

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
