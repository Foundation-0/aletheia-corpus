# Independent Blinded Scientific Audit — Track S255 / EXP-Q124 (Silicon Roofline & Impedance, Read-Only)

Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial auditor. Use ONLY parallel `read_file` calls (NO shell commands).
Read ALL five files in `$HOME/Projects/expedition/track-s255-silicon-impedance/` in ONE parallel batch, then emit your concise verdict immediately:
1. `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c`
2. `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance_bench.py`
3. `$HOME/Projects/expedition/track-s255-silicon-impedance/test_silicon_impedance.py`
4. `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_VERDICT.json`
5. `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_REPORT.md`

## Adversarial Checklist
1. **C11 Soundness & Anti-DCE Integrity (`silicon_impedance.c`):**
   - Any undefined behavior (signed overflow, strict-aliasing violations, out-of-bounds SIMD loads/stores, uninitialized memory)?
   - Are ALL roofline and P1..P5 inner loops genuinely immune to compiler dead-code elimination (real volatile sinks / dependent checksums, not constant-folded)?
   - Are P1 (`int8` matvec), P2 (`uint64`/AVX2 3-SAT), P3 (`__int128` exact-Q), P4 (sparse `ReLU^2` MoE vs dense), and P5 (`SOLG` RK4 + Physarum) mathematically authentic?
2. **Roofline Physics & Impedance Honesty (`silicon_impedance_bench.py`, `STAGE1_VERDICT.json`):**
   - Is `eta_hw = T_meas / T_roof` computed honestly from measured hardware ceilings (no arbitrary fudging, `eta_hw >= 1.0`, honest RAPL unavailability disclosure)?
   - Does the `N* = 256` L2/L3 cache-spill MoE discovery (`6.47x` speedup, H4 reversal for `B=1`) hold up from the actual buffer sizes and code?
3. **Test Suite & R5 Controls (`test_silicon_impedance.py`):**
   - Zero bare `assert`s, zero tautologies, authentic R5-A (1-bit checksum flip), R5-B (cold vs warm flush), R5-C (`eta_hw >= 1.0`), ASan+UBSan `stderr == ""`, exact parity, and `ELF=0` inside workspace?
4. **Report Consistency, Law-4 Attribution, & Hygiene (`STAGE1_REPORT.md`):**
   - Do ALL reported roofline numbers, P1..P5 speedups/impedances, and caveats match `STAGE1_VERDICT.json` verbatim?
   - Zero raw user home paths or secrets?

## Required Output Format (Concise)
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- 1-line status for each of the 4 checklist areas
- `DEFECTS:` numbered list with exact `file:line` and severity (`P0` blocking / `P1` material / `P2` minor), or `DEFECTS: NONE`.
