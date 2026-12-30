# Palomar Specification Sheet: Fixed-Width Clifford+T Arithmetic Frontier with Pure-Init Lean Verification

## Summary

This entry registers two connected results in exact quantum circuit arithmetic. The first is a fixed-width Clifford+T circuit optimization study covering 19 benchmarks with 639 verified schedules and 73 Pareto-optimal QASM circuits.

The second is a pure-Init Lean 4.37.1 formalization that proves five literal gate-list unitary amplitude equivalences, including global phase, using a discrete-derivative mod-8 phase-polynomial certification engine.

Both results are CPU-only, use zero GPU, and are independently reproducible from pinned commits.

## Result 1: Clifford+T Arithmetic Frontier

- Repository: Foundation-0/math0
- Pull request: https://github.com/Foundation-0/math0/pull/498
- Commit: 62cd1a3ae10004af5fb1dab90e8a8c47a6707f7e (141 files)
- Verifier: verify_quantum_tcount.py, SHA-256 29840e8ba9f39afcea3451831bd273b35c4a735916f50225f4753d0b790afa0f

The study covers 19 benchmark circuits across quantum arithmetic primitives: quantum carry-lookahead adders, comparators, modular reduction, Hamming-weight circuits, modular multiplication, and GF(2^m) multiplication for m from 5 to 10. Each schedule is verified by exact unitary simulation. The verifier runs in three isolated Python modes with byte-identical output.

Headline Pareto-optimal results (T count / T depth / CNOT count):

| Benchmark | Width | T / Depth / CNOT | Improvement |
|---|---|---|---|
| qcla_adder_10 | 36 | 79 / 20 / 208 | 52 fewer T than prior best 131 |
| qcla_com_7 | 24 | 67 / 16 / 120 | 24 fewer T than prior best 91 |
| adder_8 | 24 | 79 / 27 / 146 | 74 fewer T than prior best 153 |
| gf2^8_mult | ? | 99 / 5 / 712 | 24 fewer T than prior best 123 |
| gf2^10_mult | ? | 139 / 5 / 1157 | 18 fewer T than prior best 157 |

Two benchmarks remain open and are disclosed as such: mod_red_21 (best 70 versus reference 64) and gf2^5_mult (best 59 versus reference 49). The search did not close these gaps.

Verification: 3 runs under python3 -I -B, -I -O -B, and -I -B -W error all return RC=0 with zero stderr and byte-identical stdout (SHA-256 069d484e837661ac399ad90e43c0964d9af158a1a09430e8b2d7c33276b391db). All 102 mutation controls are rejected. Fresh-clone checksum verification passes 140/140.

## Result 2: Pure-Init Lean 4.37.1 Formalization

- Repository: Foundation-0/math0
- Pull request: https://github.com/Foundation-0/math0/pull/499
- Commit: e15f901b4b0854b6278a8710b258288081872fee (49 files)
- Shared bundle with Result 1: lean_handoff_bundle.json, SHA-256 2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84

The formalization proves five literal gate-list unitary amplitude equivalences in Lean 4.37.1, importing only Init with zero Mathlib dependencies. Each theorem states that a candidate circuit and a reference circuit produce identical unitary matrices on all input-output pairs, including global phase, with zero ancillas and zero measurements.

| Theorem | Qubits | Reference gates | Candidate gates | T / Depth / CNOT |
|---|---:|---:|---:|---|
| adder10_79_20_208_exact | 36 | 113 | 307 | 79 / 20 / 208 |
| com7_67_16_120_exact | 24 | 95 | 229 | 67 / 16 / 120 |
| gf4_39_4_138_exact | 12 | 33 | 221 | 39 / 4 / 138 |
| u14_adder_exact | 36 | 113 | 348 | 90 / 25 / 238 |
| u14_com_exact | 24 | 95 | 312 | 67 / 27 / 203 |

The proof engine uses discrete-derivative mod-8 phase-polynomial certification. The key lemma check8_sound proves that a Boolean phase polynomial over Z/8Z correctly determines the unitary action on all basis states. Phase coefficients are checked through discrete derivatives (one per path variable) rather than exhaustive subset evaluation.

This reduces the check from tens of thousands of subset evaluations to a linear number of derivative computations.

Build and verification:

| Check | Result | Wall time |
|---|---|---:|
| lake build CliffordT (clean) | RC=0, 73 jobs, 0 warnings | 39.85 s |
| leanchecker --fresh CliffordT | RC=0 | 129.63 s |
| Axiom audit (13 declarations) | propext, Classical.choice, Quot.sound only | 0.83 s |
| Negative controls | 24/24 rejected | 41.85 s |
| Regenerated files identical | 27/27 | n/a |
| SHA256SUMS | 48/48 OK | n/a |

The largest proved equivalence is a 36-qubit circuit with 307 physical gates. The fresh kernel check re-verifies all of Init on one thread, which accounts for the 129.63 s wall time. The library's own slowest module takes 13.44 s.

## Scope and Limitations

The theorems cover five specific literal gate lists. They do not establish optimality, other circuit widths, or general circuit families. T depth uses a specified clock rule for the given gate order and is not a minimum over reorderings. Hardware noise, routing, and connectivity are not modelled. Two of the 19 benchmarks in Result 1 remain open frontier problems.

## Reproduction

All artifacts are pinned by SHA-256 manifests. The verification pipeline runs CPU-only with no GPU and no network access. Independent fresh-clone reproduction confirms all checksums, build results, and kernel checks.
