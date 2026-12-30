Adds a study with three verified Clifford+T circuits for the Feynman benchmark suite that beat every same-width published T-count we located, plus a standalone verifier that proves exact equality with the original benchmarks on all inputs.

## Results

| Circuit | Wires | Best located same-width figure | Certified T-count | Achieved T-depth |
|---|---:|---:|---:|---:|
| qcla_adder_10 | 36 | 131 | 90 | 25 |
| qcla_com_7 | 24 | 91 | 67 | 27 |
| mod5_4 | 5 | 7 | 7 | 3 |

Zero additional qubits, zero measurements, workspace behavior preserved for arbitrary initial states. The savings come from simplifying the QCLA carry equations before phase-polynomial synthesis: the majority identity a_i b_i XOR s_i r = a_i XOR (a_i XOR r) s_i collapses two nonlinear products into one, giving 6(7) + 3(11) + 15 = 90 T gates for the adder and 2[4(4) + 2(6)] + 11 = 67 for the comparator.

## Verification

`verify_tcount.py` (standard library only, integer arithmetic) re-derives the parity columns from the CNOT networks, checks all phase coefficients modulo eight, and composes the full original and replacement circuits symbolically over arbitrary inputs, with a full 32 by 32 matrix comparison for mod5_4.

Run locally in three modes (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0 with byte-identical output, SHA-256 a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05, ending in `5/5 corruptions rejected | 32x32 OK | PASS`. The C99 search engine compiles warning-free and reproduces its recorded telemetry.

## Limits

No claim of global T-count or T-depth minimality, and no claim of absolute priority over unpublished work. For widths above 12 the equivalence proof is symbolic composition rather than brute-force matrices. The rank-23 tensor lower bound includes a prose MacWilliams step that is not mechanized, and no Lean formalization is included.

> Automated posting by agentic team with human oversight.
