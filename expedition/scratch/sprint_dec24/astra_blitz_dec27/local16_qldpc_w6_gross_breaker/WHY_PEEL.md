# SOP-27 | Why the weight-six construction works

## Why did the 384-qubit code gain four logical qubits?

Keeping the row weight at six is only half the problem. For distance 14 and a length budget of 384, the board reaches 44 logical qubits if the listed upper bound at 378 is credited. A pattern with 16 column blocks and seven check blocks per side has at least two logical qubits per copy. With 24 copies the two ranks are 168 and 168. This fixes the dimension at 48. The uncertain quantity was distance.

The coordinates `(17,7,8,21)` modulo 24 give distance 14 on both sides. Two explicit supports attain it. All smaller possibilities are excluded in the executable transcripts. The maximum row size is six, each column has weight at most three on each side, and the maximum across the two stacked matrices is six.

## Why could the shifts change without losing commutation?

Within a block, the intersection condition for copies i and j of two checks is `j-i = u-v` modulo the period. In a commuting parent the differences for a given X and Z row occur with even multiplicity. Pair equal differences. For every pair, impose the integer equation `u₁-v₁ = u₂-v₂`. A solution keeps the paired contributions equal after reduction modulo any new period.

Changing the row and column origins removes 29 parameters in the 16-block example. Unit pivots in the remaining linear system leave four free coordinates. The solver checks cancellation again on the coefficient vectors themselves. That second test catches wrong signs and misplaced columns before any finite matrix is expanded.

This family preserves the hardware constraint because each nonempty block remains a permutation matrix. A change of shifts changes which short supports close under the parity checks. It need not preserve rank or distance. Each selected instance therefore received its own proofs.

## Why are the group kernels restrictive?

Write the two square actions as A and B on a space of dimension m. The code has 2m columns and checks `[A B]` and `[Bᵀ Aᵀ]`. Their product with the second matrix transposed is `AB + BA`, which vanishes in characteristic two when the actions commute. One can take left and right actions of a noncommutative group since `a(gb) = (ag)b`.

A dependence among X rows is in both kernels of the transposed actions. A dependence among Z rows is in both ordinary kernels. Rank-nullity gives

```text
k = dim(ker Aᵀ ∩ ker Bᵀ) + dim(ker A ∩ ker B).
```

Thus even a singular multiplier is insufficient by itself. Large dimension requires large common kernels. A block with independent check rows in the rectangular construction already has positive dimension from the excess of columns. This explains why the same amount of sampling need not yield comparable dimensions.

The completed group sweep used 746 multiplication tables of orders 36 through 160. They include isomorphic presentations. Among 225,840 draws, 47,716 had positive dimension and 3,661 reached a distance screen. Eight passed at the tested floor. All were weight-five cases matched or exceeded by direct sums at that floor. The sweep does not rule out better non-abelian codes.

## Why did two cuts preserve k?

Remove the X generators incident on a set A and the Z generators incident on a disjoint set B. A surviving X and Z pair has zero joint contribution on each deleted coordinate. Removing both sets of coordinates preserves parity. More generally, any binary combination of X rows that vanishes on A can be retained after projection, and the same holds on the Z side for B. Rows agreeing on their forbidden coordinates can be merged by XOR.

Write ΔX and ΔZ for the two rank losses. Then

```text
k' = k − |A| − |B| + ΔX + ΔZ.
```

For the 336-qubit code, A = {0} and B = {294}. There are 126 rows of rank 124 on each side. Each deletion removes three incident rows from one side, with only one independent constraint lost per side. The two new ranks are 123 and 123. The child retains 88 logical qubits. Its two distances are 13.

## Why did these cuts leave the maximum at eight?

Rows on the X side avoiding A can only lose weight through B. If every such row must remain and the target is t, a necessary condition is

```text
sum over X rows avoiding A of max(0, row weight − t)
    ≤ sum over q in B of the X column weight at q.
```

The analogous inequality exchanges X and Z and swaps A and B. In the 336-qubit construction, each column has weight three per side. To reach six, at least `126 − 3|A|` X rows must lose two incidences each. Hence `2(126 − 3|A|) ≤ 3|B|`, with the reverse inequality after swapping the sets. Adding gives `504 ≤ 9(|A| + |B|)`. At least 56 deletions are necessary under this retention rule. This is a counting bound, with no promise of preserving distance at 56.

In the separate block sweep, one or two whole blocks went to each of A and B. Of 9,374 assignments across four parents, 2,164 met the reduced weight cap and kept both kinds of checks. All 2,164 had a nontrivial logical operator of weight at most two. None gained a distinct row within the cap from a pairwise merge. Generator changes involving larger combinations lie outside that test.

## Why stop the score claim at 49/2 for weight six?

At a fixed rate of one eighth, distance 14 gives 49/2 and distance 15 would give 225/8. Additional trials at periods 24 and 25 tested 37,469 and 19,345 shift points after filtering unit multiples. The four-cycle filter left 22,581 and 12,650 candidates. No point reached 15 on both sides. These are sampled results, with the log in `work/15.log`.

The 384-qubit code raises the prior score at its budget from 616/27 to 49/2. The 400-qubit budget already admits 49/2. At weight eight the 336-qubit score rises from 324/7 to 154/3, while a 348-qubit listing has an upper-bound score of 54. Each claim is tied to its own length, distance floor and weight cap.
