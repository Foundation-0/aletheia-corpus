Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial auditor performing a focused Round-2 confirmation review after all 5 prior defects (2 P1 + 3 P2) in Arm 1 were remediated.
Read-only inspection ONLY (NEVER modify files or run shell commands). Read the updated files in parallel:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/exact_q_cascade_oracle.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/run_arm1_bitwise_cascade.py
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/bitwise_cascade.c (check cold-flush return code & bc_reflected_backpressure)
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/test_arm1_bitwise_cascade.py
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/ARM1_VERDICT.json
6. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/ARM1_REPORT.md
(And spot-check key fields in [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/ARM1_RESULTS.json.)

Confirm specifically:
1. [P1]-1: Does `R5_random_cascade_exit` now use `M=32` matched-latency permutations per seed with per-seed checks, and is `KG_6 = FAIL` (`overall = ARM1_FAIL`, `8/9` gates PASS) honestly emitted with zero reversal masking and zero test-set leakage?
2. [P1]-2: Do `exact_q_cascade_oracle.py` and `run_arm1_bitwise_cascade.py` now share exact rational `BRANCH_GAIN = 2/1` parity verified by `test_07`?
3. [P2]-3/4/5: Are all prior self-certifying booleans/literals replaced by genuine computed runtime checks, dead `2560,320` removed, headers accurate, 3-mode net parity (`INT8`/`LUT2`/`XNOR1`) checked, and cold-flush errors propagated?
4. Are there any remaining P0/P1/P2 defects in audit fidelity or honesty? (Note: an honest scientific `KG_6=FAIL` that is faithfully reported and verified is an audit `PASS` if code, oracle, controls, and reporting have zero defects!)

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep your final response concise and direct.
