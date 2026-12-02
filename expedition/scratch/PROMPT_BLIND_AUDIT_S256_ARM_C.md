# Independent Blinded Scientific Audit — Track S256 Arm C (Resistance + Physarum Lean Prover, Read-Only)

Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial auditor. Use ONLY parallel `read_file` calls (NO shell commands).
Read ALL five files in `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/` in ONE parallel batch, then emit your verdict immediately:
1. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/resistance_lean_prover.py`
2. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/test_arm_c_prover.py`
3. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/benchmark_manifest.json`
4. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/ARM_C_VERDICT.json`
5. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_c_lean_prover/ARM_C_REPORT.md`

## Adversarial Checklist
1. **Zero Leakage & Fair Benchmark (`benchmark_manifest.json`, `resistance_lean_prover.py`):**
   - Are all 60 held-out theorems genuinely drawn from the unseen test split (0 train/val overlap, 0 ground-truth proof body tokens leaked into goal prompts)?
   - Are `B0_bfs`, `B1_syntax_len`, `B2_m5_greedy`, `M_within_only`, and `M_resistance_physarum` evaluated fairly on the exact same 60 theorems, 10 tactic arms, and `B_max = 10` budget?
2. **`KG-0` Kernel Integrity & Resistance/Physarum Math:**
   - Does EVERY accepted proof pass genuine live `lean` verification + `#print axioms` with ZERO `sorry`/`admit`/`axiom`/`native_decide`?
   - Does `M_resistance_physarum` genuinely implement Series-Parallel Effective Resistance + online *Physarum* reflected back-pressure without peeking at ground-truth or future theorems?
3. **R5 Negative Controls & Test Suite (`test_arm_c_prover.py`):**
   - Are `R5_sorry_trap` and `R5_scrambled_m5` authentic (not self-throw stubs or skipped), and does `test_arm_c_prover.py` contain ZERO bare `assert`s and ZERO tautologies?
4. **Honesty, Law-4 Caveats, & Hygiene (`ARM_C_VERDICT.json`, `ARM_C_REPORT.md`):**
   - Do ALL reported solve rates, mean call counts, deltas, and R5 findings (including `KG-D4 = PARTIAL` and the `intro_grind` anti-calibration catch) match `ARM_C_VERDICT.json` verbatim?
   - Zero raw user home paths or secrets?

## Required Output Format (Concise)
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- 1-line status for each of the 4 checklist areas
- `DEFECTS:` numbered list with exact `file:line` and severity (`P0` blocking / `P1` material / `P2` minor), or `DEFECTS: NONE`.
