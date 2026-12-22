# Why-Peel: weighted rank-3 spectral Turan and exact copositivity

Setting: `A >= 0` symmetric, zero diagonal, supported on a graph `G` with clique number `omega`. The question is whether the sum of the squares of the `l` largest positive eigenvalues is at most `(1 - 1/omega) |A|^2` (Frobenius norm).

Labels: **EXACT** = checked in integers by `verify_cluster2_exact.py` (some also in Lean). **PROVED** = short argument given here. **FLOAT** = multi-start numerical search, evidence only. **OPEN** = not settled.

## 1. Results

| Question | Answer | Label |
|---|---|---|
| Violation at `omega = 3` | `n = 9`, ratio `21153253411616/31727930590809 = 0.666708` | EXACT |
| Compact 9-vertex witness | `194766224/292146085 = 0.666674` | EXACT, Lean |
| Smaller orders | `n <= 5` impossible (PROVED). `n = 6, 7, 8`: every maximal K4-free graph with chromatic number above 3 stays at `2/3` | FLOAT for 6 to 8 |
| So `n_min` | At most 9 is EXACT; equal to 9 rests on the FLOAT sweep | mixed |
| Best ratio found | `n = 10`: `6760457467824/10084301791405 = 0.670394`, up from `466042/696303 = 0.669309` at `n = 11` | EXACT value |
| Compact 10-vertex witness | `30027/44911 = 0.668589`, coordinates at most 8 | EXACT, Lean |
| `omega = 4` | Violated: `n = 13`, `3596541599306/4782870540603 = 0.751963`; `n = 14`, `28133/37472 = 0.750774` and `40844622793753/54211560753646 = 0.753430` | EXACT, Lean for `28133/37472` |
| `omega = 5` | Violated: `n = 16`, `37689169582086/47050731899815 = 0.801033` | EXACT |
| `omega = 6` | Violated: `n = 22`, `160532286465298/192299638823703 = 0.834803` | EXACT |
| All `omega >= 3` | No family or proof found | OPEN |
| Unweighted or vertex-weighted, `omega = 3` | No violation found | FLOAT, plus a bounded EXACT gate |

Every witness for `omega = 4, 5, 6` uses vectors in `Z^3`. So three eigenvalues already break the bound there, which is stronger than breaking it with `omega` eigenvalues.

The FLOAT optimum for `omega = 3` is the same number, `0.6703943762`, for annealing at `n = 10, 11, 12, 13, 14` and for the sweep of all 491 maximal graphs at `n = 11`. It looks like a plateau, not a proven supremum. For `omega = 4` the sweeps of maximal graphs at `n = 8, 9, 10` and annealing at `n = 11, 12` found nothing above `3/4`.

## 2. Three lemmas that carry the peel

**Certificate lemma (PROVED).** Let `S` be PSD of rank at most `l`. By von Neumann's trace inequality and Cauchy-Schwarz, `<A,S>^2 <= (sum of top l positive eigenvalue squares of A) |S|^2`. Take `S_ij = <x_i,x_j>` and `A_ij = max(S_ij, 0)` on edges. Then the spectral ratio is at least `N/D`, with `N = sum over edges of A_ij^2` and `D = sum S_ij^2`. Conversely, the best ratio over all `A` equals the best `N/D`. Adding edges never lowers `N`, so for edge weights only maximal graphs matter.

**Pinching lemma (PROVED).** If `G` is `c`-colourable, let `P(S)` be the block diagonal part of `S` along the colour classes. For PSD `S`, `S <= c P(S)`, so `|S|^2 <= c <S,P(S)> = c |P(S)|^2`. Hence `N/D <= 1 - 1/c`. A violation needs chromatic number above `omega`. Every K4-free graph on at most 5 vertices is 3-colourable, which settles `n <= 5`.

**Complete positivity lemma (PROVED).** Suppose `S = sum_a u_a u_a^T` with all `u_a >= 0`. Then `S o S = sum_{a,b} (u_a o u_b)(u_a o u_b)^T` is a sum of squares of nonnegative vectors. Motzkin-Straus applied to each term gives `N/D <= 1 - 1/omega`, in any rank and for any `omega`.

## 3. Peel of Pilot 2: why rank 2 holds and rank 3 breaks

**Layer 1. Why does the third eigenvalue matter?** Because the certificate vectors move from the plane to space.

**Layer 2. What does the plane have that space lacks?** If planar vectors are pairwise non-obtuse, they fit in a quarter plane. Rotate it onto the positive quadrant and the coordinates become nonnegative. So a rank-2 PSD matrix with nonnegative entries is always completely positive, and the lemma closes the case. In space, pairwise non-obtuse vectors need not fit in any rotated orthant. Points around a circular cone are the standard example.

**Layer 3. Is that really the mechanism, or do the violations only use obtuse pairs?** This was tested with a penalty on negative inner products. A 9-vertex violation survives with every Gram entry positive (least entry 54):

`7036373351803/10554494680733 = 0.6666708 > 2/3` (EXACT)

By the lemma this rank-3 Gram matrix is entrywise nonnegative and PSD but not completely positive. Any non-obtuse violation must lie in the gap between those two cones. The gap is empty in rank 2, and this witness shows it contains violations in rank 3. Obtuse pairs raise the 9-vertex best only from `0.6666724` to `0.6667079` (FLOAT).

**Layer 4. Does this prove all of rank 2?** No. It proves the non-obtuse planar case. With obtuse pairs, one natural extension (choose a single orthogonal frame and pinch along its quadrants) fails: some planar configurations have defect about `-0.0207` in every sampled frame (FLOAT). For the full rank-2 statement the supplied roadmap cites an announced proof with specialist review pending. This work neither uses nor checks it.

## 4. Peel of the edge-weight versus vertex-weight gap

**Layer 1. Why can edge weights win?** The optimal `A` is the positive part of `S` on edges, so it has a free value on every edge. Vertex weights give only `n` parameters: `A_ij = s_i s_j` on edges.

**Layer 2. Is there a proved obstruction?** Only a partial one. Pinching covers chromatic number at most 3. Motzkin-Straus alone controls `lambda_1`, not three eigenvalues. No Cauchy-Schwarz argument was found that separates the two classes.

**Layer 3. What does the search say at `omega = 3`?**

- FLOAT: all K4-free graphs on 6 to 9 vertices that are twin-free with chromatic number above 3 (1, 15, 324 and 11919 graphs), with optimised vertex weights. None exceeds `2/3`. The 9-vertex layer had only 2 starts per graph.
- FLOAT: 21 and 123 such graphs among the maximal ones at `n = 10` and `n = 11`, 736 circulants with 10 to 21 vertices, and 22 named graphs (cones and Mycielskians of cycles, Clebsch, Shrikhande, Chvatal, Schlafli type, Petersen cone and others). None exceeds `2/3`.
- EXACT: all 426 K4-free graphs with chromatic number above 3 on at most 8 vertices, 28 maximal ones on 9 vertices, 103 on 10 vertices, and 2496 blow-ups with class sizes 1 or 3, are strictly below `2/3`.
- Control: the same code finds the 7-cycle at `omega = 2` with three eigenvalues (`0.50785 > 1/2`), so it can detect a violation.

In these runs the optimal weights usually collapse onto a triangle or another 3-colourable part, where the value is `2/3`. That is an observed pattern, not a theorem.

**Verdict.** The kill gate did not fire. No unweighted counterexample to Elphick-Linz-Wocjan was found, and no proof that one is impossible. True bedrock is **not** reached for this branch.

## 5. Peel of Bridge 4: why copositivity is the right language

Fix directions `x_i` and let `p_i >= 0` be squared lengths. Then `(1 - 1/omega) D - N = p^T M p` with `M = (1 - 1/omega) K - A_G o K+`, `K_ij = <x_i,x_j>^2`, and `K+_ij` the same with negative inner products set to zero. The inequality holds for these directions exactly when `M` is copositive.

- **Rayleigh cuts apply** because one integer vector `p >= 0` with `p^T M p < 0` is a complete exact certificate.
- **Orbit quotients apply** because a permutation fixing `M` maps witnesses to witnesses. The adapter checks the permutations exactly before using a hard quotient.
- **A PSD test answers a different question.** For three equal directions and one edge (`omega = 2`), `2M = [[1,-1,1],[-1,1,1],[1,1,1]]`. On `p >= 0` the form is `(p1-p2)^2 + p3^2 + 2 p3 (p1+p2) >= 0`, so `M` is copositive. But `(1,1,-1)` gives `-3`. A PSD test reports a failure that is not a violation, and its negative eigenvector gives no graph witness.

**Benchmark (EXACT, `bridge4_verge_copositivity.py`).**

| Run | Route | Evaluations | Outcome |
|---|---|---|---|
| `omega = 3`, 10 vertices, `p` in `{0..3}^10` | Gate 3 Bees | 124 | admitted, `392228/587971 > 2/3` |
| `omega = 4`, 14 vertices, all supports | Gate 1 raw sweep | 13249 of 16384 | admitted, `28133/37472 > 3/4` |
| `omega = 3` with three cloned vertices | Gate 1 hard orbit, 8192 points to 3456 orbits | 137 | admitted, `30027/44911 > 2/3` |
| `omega = 2`, rank 2, 5-cycle, six planar fans | Gate 1 raw sweep | 1458, exhaustive | none admitted, maximum exactly `1/2` |

Six tampers are rejected by the firewall, including a K4 with ratio `3/4` and an added edge that creates a K4 with its ratio recomputed.

Limits. The directions came from the earlier C++ search; Verge searched only over `p`. The cloned instance was built to exercise the quotient, since the 14-vertex witness has no exact twins. `inputs/` lacks the sibling modules `verge.exact`, `verge.lakatos`, `verge.reverse_math` and `verge.lean_axiom_auditor`, so the adapter uses small local stand-ins for `require`, `frac_str` and the axiom footprint check. Gate 0 and the live M9 gate were not exercised.

## 6. Four-test sieve

T1: prototype, bug or capacity limit. T2: change of basis or representation. T3: dual, quotient or inversion. T4: explicit bedrock certificate.

| Claimed barrier | T1 | T2 | T3 | T4 | Status |
|---|---|---|---|---|---|
| "Rank 3 breaks at `n = 11`" | Capacity limit: a full sweep reaches 9 | Gram vectors replace eigenvalues | Dual certificate `S` | Integer witness at 9; lower bound proved only to 5 | False bedrock, moved to 9 |
| "`0.669309` is the ratio" | Capacity limit | Same | Same | None for the supremum | Improved to `0.670394`; supremum OPEN |
| "Failure is special to `omega = 3`" | Too few vertices were tried | Rank-3 vectors suffice | Same | Witnesses at 4, 5, 6 | False bedrock; all `omega` OPEN |
| "Rank 2 is special" | Not a bug | Rotation into the quadrant | Cone duality: completely positive versus nonnegative PSD | Lemma, plus the non-obtuse 9-vertex witness | Bedrock for non-obtuse vectors only |
| "Vertex weights are safe" | Search could still be too small | Class sizes as squared weights | Pinching for 3-colourable graphs | None | OPEN |
| "PSD relaxation is enough" | Not a bug | Restrict to `p >= 0` | Copositive cone versus PSD cone | The 3 by 3 example | True bedrock |

## 7. Lean certificate

`WeightedSpectralTuranCounterexample.lean` has no imports. For the compact witnesses at `n = 9`, `10` (`omega = 3`) and `n = 14` (`omega = 4`) it checks graph symmetry, clique-freeness, `<A,S> = |A|^2`, the strict integer inequality, and the exact ratio. The step from that inequality to eigenvalues is the certificate lemma above. It is pen and paper, **not** formalised.

## 8. Reproduce

```
python3 -I -B verify_cluster2_exact.py
python3 -I -B bridge4_verge_copositivity.py
lean WeightedSpectralTuranCounterexample.lean
```

The verifier reads the graph tables in `work/`, so keep that folder beside it. FLOAT claims come from logs in `work/`, except the vertex-weighted sweep on 6 to 9 vertices, whose output survives only in the first session log `c2_opus56.log`.
