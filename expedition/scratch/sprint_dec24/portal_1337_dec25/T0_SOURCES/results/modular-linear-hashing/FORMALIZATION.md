# Lean formalization

Source: [proof.md](proof.md). Module: [`lean/Conjectures/ModularLinearHashing.lean`](../../lean/Conjectures/ModularLinearHashing.lean), namespace `ModularLinearHashing`.

Throughout, `p` is a prime, `A` is a set of residues modulo `p` with `n` elements, `log` is the natural logarithm and `R A L d` is the largest number of elements of `A` on an `L`-term progression of step `d`. The function `maxLoad A u v` is the fullest of the `n` bins under `a ↦ ((u a + v) mod p) mod n`, and `len p n` is the ceiling of `p / n`.

## Theorems

| Name | Statement | Source |
|---|---|---|
| `expected_max_load` | For `2 ≤ n < p`, the average of `maxLoad A u v` over all pairs `(u, v)` is at most `200066 (p log 2n)^(1/5)`. | Theorem 1, hashing |
| `expected_progression_hits` | For `2 ≤ n < p`, the average of `R A (len p n) d` over nonzero `d` is at most `200065 (p log 2n)^(1/5)`. | Theorem 1, equation (1) |
| `expected_max_load_small_prime` | For `2 ≤ n < p`, real `ε` and `p ≤ n^(5/3 - ε)`, the average maximum load is at most `200066 n^(1/3 - ε/5) (log 2n)^(1/5)`. | Consequence of Theorem 1 |
| `proposition` | If `64 ≤ K ≤ min(n, L)`, `K L ≤ 2p` and every step in a set `D` of `M` nonzero steps has `R A L d ≥ K`, then `M² K⁵ ≤ 805306368 n² L² (M + n L) log 2K`. | Section 2, equation (3) |
| `common_neighbor` | For `λ ≠ 0, 1` and `1 ≤ L ≤ p/2`, the sum of `g_λ(x_d + i d)` over the `M` chosen steps `d` and chosen indices `0 ≤ i < L` is at most `2n(M + nL)`. | Equation (4) |
| `all_directions` | If `64 ≤ K`, `K² ≤ p` and `A` contains a `K`-term progression of every nonzero step, then `n ≥ 10⁻⁵ min((p K³ / log 2K)^(1/2), (p² K² / log 2K)^(1/3))`. | Theorem 2, equation (2) |
| `all_directions_quarter` | If `p ≥ 64⁴` and the hypothesis holds with `K` the floor of `p^(1/4)`, then `n ≥ 10⁻⁶ p^(5/6) / (log p)^(1/3)`. | Theorem 2, case `K = ⌊p^(1/4)⌋` |

The implicit constants of the source are replaced by the explicit ones above. They are not optimized. For `n ≤ 10⁹` the load bounds are weaker than the elementary bound `min(n, ⌈p/n⌉) + n/p`. `all_directions` does not assume `n < p`.

## Not formalized

Theorem 3 in [large.md](large.md) (the bound `n^(1/3 - δ)` for large primes and for real linear hashing) is not formalized. The comparisons with earlier bounds in the source are prose. The unrestricted problem remains open.

## Checks

The module compiles with `-DwarningAsError=true` under the pinned toolchain. It contains no `sorry`, `admit`, `native_decide`, custom axiom or `unsafe` declaration. `#print axioms` on the theorems in the table reports only `propext`, `Classical.choice` and `Quot.sound`. The module is imported by `lean/Conjectures.lean` and registered in `lean/ProofAudit.lean` and `scripts/verify_lean.sh`. An agent reviewed the statements adversarially against proof.md. This is not independent human review.
