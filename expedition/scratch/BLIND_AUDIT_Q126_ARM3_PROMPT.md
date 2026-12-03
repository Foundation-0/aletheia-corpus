You are an independent adversarial scientific & code auditor performing a blinded verification review.
Read-only inspection ONLY (NEVER modify files or run destructive commands). Read all files below thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/exact_q_tile_oracle.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/tile_moe_kernel.c
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/run_arm3_tile_moe.py
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/test_arm3_tile_moe.py
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/ARM3_VERDICT.json
6. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/ARM3_REPORT.md
(And inspect key sections of [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/ARM3_RESULTS.json to verify numerical parity.)

Audit checklist (report PASS/FAIL per item with exact file:line citations):
1. Exact-Q Tile-Wave Oracle: Strictly `fractions.Fraction`/`int`, zero float contamination, zero bare `assert`s, non-vacuous packing energy & instantaneous redirection proofs?
2. Real C11 AVX2 Tiled MoE Kernel: Genuine AVX2 tiled execution (`d=256`, `B_tile=8/16`), scalar parity (`FP32<=4.77e-7`, `INT8 diff=0`), honest wall-clock `ns/tok` measurement?
3. Matched-Control & 3-Shift Fairness: Identical param counts, identical 3 seeds, zero test-set leakage across M6, Zipf->Unif, and Unif->Burst shifts comparing `B0..B3` vs `M_inst_tile_p3` (zero frozen walls, zero aux loss)?
4. R5 Falsification Controls: Are `R5_inverted_tile_pressure` and `R5_shuffled_labels` domain-valid runs through the real router & C11 kernel?
5. Programmatic Verdict, Report Fidelity & Law-4 Honesty: All 5 kill gates derived programmatically (zero self-certifying booleans)? Exact parity between `ARM3_REPORT.md` (and docstrings!), `ARM3_VERDICT.json`, and `ARM3_RESULTS.json`? Is `KG_3=PARTIAL` / overall `PARTIAL` (`N0`) honestly classified?

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
