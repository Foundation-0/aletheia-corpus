# Stage-1 Verification Report: `EXP-OMNI-ROLLER-OPERATORS-V1` (Portal `532`)

- **Verdict (`Law-1` / `Law-4: N0`):** **`CONFIRMED`** (`overall_pass=True`, mode=`LIVE_LEAN_KERNEL_VERIFIED`, `$0.00` CPU-only)
- **Payload SHA-256:** `e06ae619eb43a1ee34835261d5252dad97419cd6cb4e14d3d54c09c4aec182cb`
- **Preregistration SHA-256:** `e8f1250c0367507ff5fc6c19eab64491c4d8e0e4f1ea1f711688e2ae31e5e122`
- **SOP-11 External CLI Peer:** `qwen/qwen4-max` (pre-execution mathematical stress-test & R3 placement refinement)

## Kill Gates (`KG-OR-1`..`KG-OR-6`)

| Gate | Status | Key Evidence |
| --- | --- | --- |
| `KG-OR-1` | `PASS` | Pure-`Init` Lean `4.36.0` `OmniRollerOperators.lean`: `282` literal `[]` (`157` R1-R5 domain + `125` core), `packages=0`, `lake build` warnings=`0`, `leanchecker --fresh RC=0` |
| `KG-OR-2` | `PASS` | Pfaffian `5/5` lateral=`1/1` vs longitudinal=`0/1`; 3-omni (`det=320` & `Q(sqrt(3))`) + 4-Mecanum `0/1` synthesis; 2-arc chord `d=1/256 -> 32/1`; Lie commutator `eps=1/32 -> 128/1`; RK4 unicycle 2-arc `20.0083x` & 4-arc `28.2902x` (`err=2.01e-17`); `S^2` Cayley `0/1` norm err & `21.3535x` advantage |
| `KG-OR-3` | `PASS` | 4-Mecanum `JJ^+=I_3`, `Jn_0=0`, exact Pythagorean `||J^+v+a n_0||^2=||J^+v||^2+4a^2` (`0/1` residual), projector & Parseval exact; wrong-null `(1,1,-1,-1)` yaw drift `['0/1', '0/1', '-1/1']`; `PC-WSC` (`d=32,r_b=12`) leakage `1.290e-16` vs `0.6034` isotropic (`Parseval err=0.0`); `5/5` rank-deficient alignment witnesses verified |
| `KG-OR-4` | `PASS` | Diagonal zero-crossing `2 -> 0` deadzone wheels via `a=1/2` (`0/1` vel err, `4/4` Kamm-safe, effort `1/1`); over-preload `a=3/2` Kamm margin `-13/4`; empty window `F=9/4,b=1/2` `[]`; forced-negative minimax `v=(1,-1,-1)` `a=-1` cuts peak `3 -> 2`; peer counterexample `v=(11/4,0,0)` feasible at `a=0`; 2-D Kamm lateral margin `-5/4`; 100-step sim RMSE `0.1162 -> 0.0000` vs over-preload `0.2165` |
| `KG-OR-5` | `PASS` | 3-payload disjoint 21-cell hex bed (`Z[sqrt(3)]`): `0/1` radial stretch, exact tangential, `0/1` vel/omega/scrub err, `I=24`, 10-step Cayley SE(2) `0/1` radius drift (`min_sep=10.6846`), stale-centroid handoff leak `28/1`, overlap floors `K=2: 2/1` & `K=3: 12/1`; R5 nulls: uniform belt err `77.33`, 256-trial energy/mean-matched shuffle scrub `24.27` & omega err ratio `1.0403`, 1-DOF lateral loss `100%` |
| `KG-OR-6` | `PASS` | Pure-Q AST `oracle_audited=True`, hygiene `hygiene_ok=True` (`0` leaks, `0` `.lake/`, `0` `__pycache__`/binaries) |

