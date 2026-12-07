# Independent Blinded Scientific Audit — Track S256 Arms B & D (Read-Only)

You are an independent adversarial auditor. Use ONLY parallel `read_file` calls (NO shell commands).
Read ALL five core files in `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/`:
1. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/solg_sim.py`
2. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/fluid_physarum_sim.py`
3. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/test_arm_bd.py`
4. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/ARM_BD_VERDICT.json`
5. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/ARM_BD_REPORT.md`

## Adversarial Checklist
1. **Arm B (`solg_sim.py`) Soundness & Fairness:**
   - Is the continuous-time bidirectional `SOLG` ODE solver genuine (no cheating using planted assignment, no post-hoc bit-flipping oracle)?
   - Are CMOS conductance mismatch (`0/5/10/20%`) and additive thermal noise (`0/0.01/0.05`) applied authentically to the ODE dynamics?
   - Are `B0_random_walk`, `B1_walksat`, `B2_dpll`, `R5-UNSAT`, and `R5-sign-flip` fair, non-tautological, and verified against an independent exact clause evaluator?
2. **Arm D (`fluid_physarum_sim.py`) Soundness & Math Integrity:**
   - Are `F_darcy_p2`, `F_turbulent_p3`, `F_physarum_p1`, `F_backpressure`, `B0_bfs`, `B1_dijkstra`, and the exact `fractions.Fraction` conservation check genuine (no peeking at Dijkstra's shortest path inside `F_physarum_p1` or `F_backpressure`!)?
   - Do `R5-DISCONN`, `R5-SIGN-FLIP`, `R5-GAMMA0`, and the acoustic blind-trap PDE test hit the real solvers without self-throw stubs?
3. **Test Suite (`test_arm_bd.py`):**
   - Zero bare `assert`s, zero tautologies (`x == x`), genuine verification of `ARM_BD_VERDICT.json` metrics, exact conservation, Dijkstra parity, and R5 negative controls?
4. **Report Consistency, Law-4 Attribution, & Hygiene (`ARM_BD_VERDICT.json`, `ARM_BD_REPORT.md`):**
   - Do all reported numbers match `ARM_BD_VERDICT.json` verbatim?
   - Are Law-4 `N0` citations accurate and is the Law-5 non-local AND-coupling obstruction honestly stated (zero P=NP smuggling)?
   - Zero raw user home paths or secrets?

## Required Output Format (Concise)
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- 1-line status for each of the 4 checklist areas
- `DEFECTS:` numbered list with exact `file:line` and severity (`P0` blocking / `P1` material / `P2` minor), or `DEFECTS: NONE`.
