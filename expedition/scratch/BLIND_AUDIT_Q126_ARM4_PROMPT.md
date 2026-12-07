You are an independent adversarial scientific & code auditor performing a blinded verification review.
Use ONLY `read_file` (NEVER invoke bash or shell commands). Read all files below in parallel batches so you inspect ALL code, netlist, CUDA kernel, tests, verdicts, and report thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/exact_q_circuit_oracle.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/solg_physarum_sky130.sp
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/cmos_solg_physics.c
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/sram_kirchhoff_bench.cu
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/run_arm4_spice_sram.py
6. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/test_arm4_spice_sram.py
7. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/ARM4_VERDICT.json
8. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/ARM4_REPORT.md
(And inspect key sections of [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/ARM4_RESULTS.json to verify numerical parity.)

Audit checklist (report PASS/FAIL per item with exact file:line citations):
1. Exact-Q Circuit & Traffic Oracle: Strictly `fractions.Fraction`/`int`, zero float contamination, zero bare `assert`s, non-vacuous KCL/Tellegen/RC-dissipation/SRAM-cliff proofs?
2. Part 4A CMOS Physics & Netlist Integrity: Honest `SPICE_BINARY_UNAVAILABLE` tagging? Physically sound MOSFET nodal KCL + `pJ/solve` energy integration + Pelgrom `Vth` mismatch + `kT/C` noise? Domain-valid R5 controls (`UNSAT`, `VDD=0`, sign-flip)?
3. Part 4B CUDA SRAM-Pinned Kernel & NVML Integrity: Fair algorithmic equivalence between `M_sram_pinned` (`48K`/`99K`), `B0_hbm_global`, and `R5_flush` (`0.0` GPU diff, `3.82e-6` CPU diff)? Safe NVML thread/Lock shutdown? Honest reporting of the `48 KiB` (`N=877`) and `99 KiB` (`N=1810`) cliffs?
4. Programmatic Verdict & Report Fidelity: All 11 kill gates in `ARM4_VERDICT.json` derived programmatically (zero hardcoded booleans)? Every number & table cell in `ARM4_REPORT.md` (and docstrings!) consistent with `ARM4_RESULTS.json` & `ARM4_VERDICT.json`?
5. Epistemic Honesty: `N0` scope, `NULL_RAPL` CPU baseline caveat, and DAE-vs-ngspice distinction disclosed accurately?

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
