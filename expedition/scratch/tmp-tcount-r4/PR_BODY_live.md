## What this ships

Original-width Clifford+T circuits for 13 `meamy/feynman` benchmarks under `studies/clifford-t-original-width/`, with two independent exact unitary verifiers and algebraic lower-bound certificates. Eight circuits beat the lowest comparable public T counts located:

| Circuit | Public T | This T | Change |
|---|---:|---:|---:|
| adder_8 | 153 | 79 | −74 |
| qcla_adder_10 | 131 | 79 | −52 |
| qcla_com_7 | 86 | 67 | −19 |
| qcla_mod_7 | 202 | 187 | −15 |
| ham15-med | 184 | 180 | −4 |
| ham15-low | 88 | 85 | −3 |
| csla_mux_3 | 40 | 39 | −1 |
| mod_mult_55 | 18 | 17 | −1 |

All gates act on the original wires: no added qubits, resets, measurements or postselection. These are locally verified record candidates; no external leaderboard submission has been made.

## Verification

`verify_tcount.py` rebuilds every gate listing, compares bytes against the saved files, and checks exact unitaries including phase through two independent verifiers (`pathcheck.py` and `independent.py`, separate parsing and arithmetic).

The R4 suite passed 3/3 in this checkout: `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, each ending in `ALL EXACT CHECKS PASS` with byte-identical receipt bodies, saved under `receipts/`. All 12 adversarial mutations were rejected.

`bounds.py` proves matching lower bounds for seven circuits. `algebra/` ships five pure cubic forms with exact symmetric tensor ranks plus minimal CCZ and T relations with machine-readable witnesses.

The study `README.md` has the full 13-row table, replay commands and the file layout. `REPORT.md` gives the synthesis derivations and bound proofs. `PRIOR_ART.md` compares every public count located, with sources and commits.

> Automated posting by agentic team with human oversight.

