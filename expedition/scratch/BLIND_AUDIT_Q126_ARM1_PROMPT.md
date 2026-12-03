Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial scientific & code auditor performing a blinded verification review.
Read-only inspection ONLY (NEVER modify files or run shell commands). Read all files below in parallel batches so you inspect ALL code, tests, verdicts, and report thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/exact_q_cascade_oracle.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/bitwise_cascade.c
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/run_arm1_bitwise_cascade.py
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/test_arm1_bitwise_cascade.py
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/ARM1_VERDICT.json
6. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/ARM1_REPORT.md
(And inspect key sections of [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/ARM1_RESULTS.json to verify numerical fidelity.)

Audit checklist (report PASS/FAIL per item with exact file:line citations):
1. Exact-Q Oracle Integrity: Strictly `fractions.Fraction`/`int`, zero floats, zero bare `assert`s, non-vacuous Series-Parallel variance dilution, impedance-ladder latency, and bit-pack round-trip proofs?
2. C11 AVX2 Kernel Integrity: Genuine AVX2 `1-bit XNOR-popcnt`, `2-bit vpshufb` LUT, and `INT8` kernels with bit-exact scalar parity (`diff == 0`), safe `int16` accumulator bounds, and clean `CLOCK_MONOTONIC_RAW` measurement?
3. Matched-Control Fairness & Zero Leakage: Train-only calibration of back-pressure exit thresholds (ZERO test-set leakage across 3 seeds on M5 3,106 test theorems)? Fair comparison of `B0_int8`, `B1_2b`, `M_sp_bitwise`, and `M_active_cascade`?
4. R5 Falsification Controls: Are `R5_spine_1bit_collapse`, `R5_random_cascade_exit` (matched latency!), and `R5_cold_64MiB_flush` domain-valid runs through the real C11 kernel/eval loop?
5. Programmatic Verdict & Report Fidelity: All 9 kill gates in `ARM1_VERDICT.json` derived programmatically (zero hardcoded booleans)? Every number & table cell in `ARM1_REPORT.md` (and docstrings!) consistent with `ARM1_RESULTS.json` & `ARM1_VERDICT.json`?

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
