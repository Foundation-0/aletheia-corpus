# CLOUD26 — Four exact tests completed

[**Open the full research report, four standalone Python scripts and four Init-only Lean proofs**](https://chatgpt.com/space/page_8eca4ba382c881919fc59effe064afb3)

All four computational experiments ran in Cloud. I verified that the saved report preserves all eight source blocks exactly.

## 1. Matrix multiplication — A stronger lifting obstruction

**The published AlphaTensor 47-term binary \(4\times4\) decomposition cannot be lifted to an integer algorithm by adding one product that vanishes modulo two.**

The hidden assumption is that binary success implies liftability.

I replaced it with a minimum-flattening-rank obstruction on the first-order correction space.

\[
\mu_i(D)=\min_X\operatorname{rank}_{\mathbb F_2}
\left(\operatorname{flatten}_i(b+JX)\right).
\]

| Exact computation | Result |
|---|---:|
| Jacobian rank | 2,117 |
| Augmented rank | 2,118 |
| Left-kernel dimension | 1,979 |
| First-mode corrections excluded | 65,536/65,536 |
| Second-mode corrections excluded | 65,536/65,536 |
| Third-mode corrections excluded | 65,536/65,536 |
| Minimum free first-coordinate slices | **3** |

The obstruction survives even an arbitrary single-slice correction in any mode. A 305-entry dual certificate independently establishes the original lifting failure.

This excludes a substantial family of potential 48-term constructions. Other binary starting points remain open.

## 2. Quantum LDPC — The girth heuristic fails

**Eliminating four-cycles can exclude better-distance codes.**

I exhaustively compared two normalized weight-six families over \(C_3\times C_8\) and \(C_3\rtimes C_8\), covering 53,136 ordered support pairs.

| Family | \(n\) | \(k\) | Four-cycles | \(d\) | \(kd^2/n\) |
|---|---:|---:|---:|---:|---:|
| Abelian | 48 | 4 | 0 | 8 | 16/3 |
| Nonabelian | 48 | 2 | 0 | 6 | 3/2 |
| Nonabelian | 48 | 2 | 32 | 8 | 8/3 |

All 1,296 four-cycle-free nonabelian pairs have distance six. Allowing four-cycles produces distance eight at identical length and dimension.

The replacement operator detects collisions between distinct logical classes sharing a syndrome.

The negative result is equally informative. The abelian family achieves twice the best nonabelian score in this experiment.

## 3. Ramsey — Breaking transitivity buys one vertex

**A four-orbit construction with one fixed vertex succeeds where every abelian Cayley graph of order 17 fails.**

The explicit graph has

- 17 vertices and 42 edges.
- No triangles.
- Independence number five.
- Degree sequence \(5^{16},4^1\).

The degree deficit is mathematically necessary to attain the maximum possible edge count. Transitivity forbids that deficit.

I also exhausted three larger abelian Cayley search spaces.

| Forbidden cliques | Order | Colorings covered | Feasible |
|---|---:|---:|---:|
| (3,6) | 17 | 256 | 0 |
| (4,6) | 35 | 131,072 | 0 |
| (3,10) | 39 | 524,288 | 0 |
| (5,5) | 43 | 2,097,152 | 0 |

The small witness proves a strict separation from the abelian restriction. The larger exclusions identify search spaces that can be discarded at those orders.

## 4. Neural computation — Exact robust separation

The assumption isolated here is uniform contraction.

\[
\|F_g(x)-F_g(y)\|_\infty
\leq \tfrac12\|x-y\|_\infty.
\]

For exact \(S_3\) composition, every such recurrence eventually loses distinguishability under fixed positive final-state noise.

The replacement is a quotient projection after each permutation update.

\[
M_{t+1}=Q(P_gM_t+E_t).
\]

With basis-vector amplitude eight, the projected architecture preserves exact composition indefinitely under coordinate perturbations of magnitude three. At magnitude four, ambiguity becomes unavoidable.

**37,044 exact perturbation cases passed.** The all-length preservation argument is proved by induction.

Differentiability alone does not imply this limitation. The contraction and noise assumptions are essential.

## Verification status

| Requirement | Status |
|---|---|
| Four executed Python experiments | Passed |
| Four standalone verification scripts | Included |
| Four Lean source blocks | Included |
| `import Init` only | Yes |
| Zero `sorry`, custom axioms or Mathlib | Yes |
| Lean compiler verification | Passed on 4.28.0 |
| Exact Lean 4.37.1 verification | Unverified |

The Cloud filesystem was read-only, so I ran the experiments and an in-memory Lean compiler and delivered the source through the linked private document. The Lean proofs distinguish formally checked certificates and general theorems from the exhaustive searches performed in Python.

**The strongest result is Wall 1.** Its obstruction rules out an entire algebraic repair strategy for a concrete record-level binary decomposition. I have not established publication priority or claimed an unrestricted breakthrough on any of the four walls.