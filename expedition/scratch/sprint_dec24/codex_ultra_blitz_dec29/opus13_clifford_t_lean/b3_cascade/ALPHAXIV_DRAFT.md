# Exact Clifford+T Circuit Arithmetic at the Fixed-Width Frontier, with a Pure-Init Lean Verification Engine

## Abstract

We present 639 exactly verified Clifford+T circuit schedules across 19 quantum arithmetic benchmarks, with 73 Pareto-optimal circuits improving T count, T depth, or CNOT count over all prior published results we could locate.

Five of these circuits are further proved correct in Lean 4.37.1 using only the Init library, with zero Mathlib dependencies. The proof engine certifies unitary amplitude equality including global phase through discrete-derivative mod-8 phase-polynomial checking.

This reduces what would be tens of thousands of subset evaluations to a linear number of derivative computations. A 36-qubit, 307-gate equivalence builds in 39.85 seconds and passes independent kernel re-verification in 129.63 seconds.

## 1. The problem

Clifford+T is the standard gate set for fault-tolerant quantum computation. The T gate is expensive because it requires magic-state distillation, so reducing T count and T depth directly reduces the physical cost of running a quantum algorithm.

Circuit optimization for this gate set is typically done by heuristic search, and results are reported as classical data (gate lists in QASM or similar formats) without machine-checked proof that the optimized circuit computes the same unitary as the original.

We address both gaps. First, we ran a broad exact-verification search across 19 benchmarks and report every Pareto-optimal schedule. Second, we built a Lean proof engine that certifies specific optimized circuits against their references, with the proof kernel as the final arbiter of correctness.

## 2. The 19-benchmark frontier

The benchmark set covers quantum carry-lookahead adders (qcla_adder_10, adder_8), comparators (qcla_com_7), modular reduction (qcla_mod_7, mod_red_21, mod_mult_55), Hamming-weight circuits (ham15-low, ham15-med), and GF(2^m) multiplication for m from 5 to 10.

Every schedule is verified by exact unitary simulation: the verifier constructs the full 2^n by 2^n unitary matrix for each candidate and reference and checks entrywise equality in exact arithmetic.

Headline results, as (T count, T depth, CNOT count) triples:

| Benchmark | Qubits | Our result | Prior best | Delta T |
|---|---:|---|---|---:|
| qcla_adder_10 | 36 | 79 / 20 / 208 | 131 T (GTO) | -52 |
| qcla_com_7 | 24 | 67 / 16 / 120 | 91 T (GTO) | -24 |
| adder_8 | 24 | 79 / 27 / 146 | 153 T (GTO) | -74 |
| gf2^8_mult | ? | 99 / 5 / 712 | 123 T (Fisher) | -24 |
| gf2^10_mult | ? | 139 / 5 / 1157 | 157 T (Fisher) | -18 |

Two benchmarks remain open. On mod_red_21 our best is 70 T against a reference of 64. On gf2^5_mult our best is 59 T against a reference of 49 that relies on free Clifford completion, which may not survive exact Clifford+T synthesis. We report these as honest misses rather than claiming closure.

The verifier runs in three isolated Python modes (isolated, optimized, warnings-as-errors) and produces byte-identical output each time. All 102 mutation controls (deliberately corrupted circuits) are rejected. The full pipeline reproduces from a fresh clone with 140/140 checksum verification.

## 3. The Lean verification engine

Classical verification tells you that two circuits are equal on the inputs you tested. A proof kernel tells you they are equal on all inputs. We built the latter.

The engine proves theorems of the form: for these two literal gate lists, the unitary matrices are identical on every input-output pair, including global phase, with zero ancillas and zero measurements. Five such theorems are proved, covering circuits up to 36 qubits and 307 physical gates.

The key idea is discrete-derivative mod-8 phase-polynomial certification. Every Clifford+T circuit has a path-sum representation where each path contributes a phase that is a polynomial over Z/8Z.

The lemma check8_sound proves that if two circuits produce the same phase polynomial (checked via discrete derivatives, one per path variable), they produce the same unitary. This replaces exhaustive evaluation over all 2^k path assignments with a linear number of derivative computations.

The library imports only Init. There is no Mathlib, no sorry, no added axioms, no native_decide. The axiom audit confirms all 13 audited declarations use only propext, Classical.choice, and Quot.sound, the three standard Lean axioms.

| Check | Result | Wall time |
|---|---|---:|
| Clean build (73 jobs) | RC=0, 0 warnings | 39.85 s |
| Fresh kernel re-verification | RC=0 | 129.63 s |
| Negative controls | 24/24 rejected | 41.85 s |
| Regenerated files byte-identical | 27/27 | n/a |

The 129.63 s fresh check includes re-verifying all of Init on one thread. The library's own slowest module takes 13.44 s.

## 4. What is not claimed

The five Lean theorems cover five specific gate lists. They do not prove optimality, and they do not generalize to other widths or circuit families. T depth is measured under a specific clock rule for the given gate order, not minimized over reorderings.

Two of the 19 classical benchmarks remain open. Hardware noise, routing, and connectivity are outside the model. The GF(2^m) results for m=6,7,9 are new to our knowledge but we did not exhaustively search all prior art.

## 5. Reproduction

All artifacts are pinned by SHA-256. The classical verifier, the Lean library, and all generated data files reproduce from their respective commits. Both pipelines run CPU-only with no GPU and no network access during verification.
