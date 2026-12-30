# Palomar Specification Sheet: Non-Monomial Nice Error Basis in Dimension 30 (Open Quantum Problem 6)

## Summary

This entry registers a machine-checked solution to Open Quantum Problem 6: constructing a nice error basis in dimension 30 that is not unitarily equivalent to any monomial basis. The mathematical result is due to Klappenecker and Roetteler (2003 preprint, 2005 journal).

This entry provides the first independent formal proof, checked in Lean 4.37.1 using only the Init library, with a supplementary Mathlib bridge targeting the upstream formalization.

## The mathematical result

A nice error basis is a set of d^2 unitary d-by-d matrices that are orthogonal under the Hilbert-Schmidt inner product and contain the identity. A monomial basis is one where every matrix has exactly one nonzero entry per row and column. The question is whether every nice error basis is unitarily equivalent to a monomial basis.

The answer is no. We construct an explicit counterexample in dimension 30 using a group G of order 900 = 30^2, specifically G = (F_2^2 semidirect C_3) x (F_5^2 semidirect C_3). The 900 unitary matrices built from Weyl operators and Clifford rotations form a nice error basis. The proof that this basis is not monomial rests on a group-theoretic obstruction: G has no subgroup of order 30.

## Formal verification

- Repository: Foundation-0/math0
- Pull request: https://github.com/Foundation-0/math0/pull/496
- Commit: 432feb98de737ce7744cfa7e1dce9b2c63489000

The pure-Init Lean 4.37.1 development proves both target theorems: the existence of a non-monomial nice error basis in dimension 30, and the negation of the claim that every nice error basis is shift-and-multiply. The library imports only Init. There is no sorry, no added axioms, no native_decide.

| Check | Result | Wall time |
|---|---|---:|
| Clean lake build | RC=0, 0 warnings | 33 s |
| leanchecker --fresh | RC=0, standard axioms only | 78 s |
| Python exact verifier (3 modes) | RC=0, byte-identical stdout | n/a |
| SHA256SUMS | 10/10 OK | n/a |

The independent Python verifier checks all 900 matrices entrywise, all 810,000 pairs for orthogonality, the full cocycle condition, and the subgroup obstruction by exhaustive enumeration of all 32,976 triples of elements of orders (2,5,3). Positive controls (Weyl bases in dimensions 2, 3, 5; A4 x C3; A4 x A4) are correctly identified as monomial. Five tampering controls are rejected.

## Upstream bridge

The target upstream file is FormalConjectures/OpenQuantumProblems/6.lean in the google-deepmind/formal-conjectures repository, added by https://github.com/google-deepmind/formal-conjectures/pull/11887. Both target theorems in that file remain as sorry.

A supplementary Mathlib bridge (Lean 4.36.0, matching the upstream toolchain pin) proves both theorems with statements textually identical to the upstream sorries. The bridge uses Mathlib and is separate from the pure-Init development. Axioms are propext, Classical.choice, and Quot.sound only.

## Novelty accounting

N0 (mathematical result): Klappenecker and Roetteler, "On the Monomiality of Nice Error Bases," IEEE Transactions on Information Theory 51 (2005) 1084-1089, arXiv:quant-ph/0301078. The problem was solved negatively in 2003.

N1 (independent formalization): This entry provides the first machine-checked proof known to the authors. The upstream file retains sorries for both theorems. Our search for earlier formal proofs was light and does not claim exhaustiveness.

## Scope and limitations

The construction uses dimension 30. Minimality is not claimed: the reference paper reports dimensions up to 5 as monomial, and dimensions 6 through 29 are not settled here. The pure-Init theorems are stated over any ring satisfying a positive-definite trace condition, which is more general than the complex numbers used upstream.

The Mathlib bridge specializes to the complex numbers to match the upstream statements exactly.

## Reproduction

All artifacts are pinned by SHA-256. The Python verifier uses only the standard library with exact integer arithmetic modulo the 60th cyclotomic polynomial. The Lean development builds cleanly from an empty cache. Both pipelines run CPU-only.
