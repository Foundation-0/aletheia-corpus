# Findings: exact invariants beside mixing Markov chains

**Claim.** A strictly mixing channel erases every exact invariant at a geometric rate. A side-by-side product keeps the invariant exactly and leaves the random part untouched. A contradiction has a short proof, and an exact interface has a minimum size.

`alpha` is Dobrushin's coefficient: half the largest distance between two rows. Files are in `lean/HybridAlgebra/`.

| Result | Lean anchor |
|:--|:--|
| Distance after `L` steps is at most `alpha^L` times the start distance; `alpha` is the best constant | `Dobrushin` L151, L176 |
| If `alpha < 1`, every readout has total error at least `1 - alpha^L > 0`; a binary channel attains the rate | L266, L331 |
| Separation lasts forever exactly when one power, `n(n-1)/2`, has `alpha = 1`; otherwise decay is geometric | `Boundary` L250, L313 |
| No step confuses two classes of a labelling exactly when the labels move by a permutation | L336 |
| In series, loss is strict at each step. In the product, the fiber has zero drift | `SplitStream` L99, L218 |
| Quiet guard: the marginal equals the free chain, entry by entry. Later interference fades as `alpha^m` | L279, L373 |
| A potential exists exactly when every closed walk, or every fundamental cycle, is trivial | `Holonomy` L351, L260 |
| Every contradiction has a closed walk of at most `n` steps, and a cycle needs all `n` | L385, L434 |
| `k` edge-disjoint frustrated cycles force `k` violations; tight for every group and `k` | `Packing` L50, L158 |
| Fewer messages than different rows must fail, also with randomness; two-way version | `Interface` L36, L93, L224 |
| Equality and disjointness need exactly `2^k` one-way messages; connectivity on `k+2` vertices at least `2^k` | L263, L319, L395 |
| Empty fault list implies the claim, for each of nine certificate kinds | `Checker` L118 to L646 |

**Witness numbers.** Flip rate 1/10, six steps: distance `(4/5)^6 = 4096/15625`. Odd complete graph on four vertices: disjoint cycles prove 1, half weights prove 2, the minimum is 2. On five vertices: weights prove 10/3, the minimum is 4.

**Lean.** 425 named theorems (278 theory, 147 generated from the certificates), `Init` only. Build without warnings, fresh kernel replay passes, axioms at most `propext`, `Classical.choice`, `Quot.sound`. Record: `lean_replay.txt`.

**Exact checks.** 37 of 37 genuine certificates accepted, 70 of 70 tampered ones rejected with the listed tags (all 30 tags occur), 29 of 29 malformed inputs refused. The kernel recomputes all 107 verdicts. Three Python modes agree byte for byte. Record: `receipt.json`.

**Boundaries.** `alpha = 1` for one step is necessary, not sufficient (`Boundary` L382). Disjoint cycles do not always reach the minimum (`Packing` L221). The interface bounds are for zero error only. The Python checker is compared with the Lean one on these certificates, not proved equal.

**Novelty.** N0: each classical theorem, including the fooling-set bound, which a public Lean library already has. N1: the joint `Init`-only development with one tested certificate format. No N2 claim.
