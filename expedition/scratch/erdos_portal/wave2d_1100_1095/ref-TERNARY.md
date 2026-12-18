# Adjacencies in the paired ternary construction

Start with the $`2m`$ primary weights $`3^i,2\cdot3^i`$ for $`0\le i<m`$. Order all subsets first by primary sum and then by an additive secondary weight vector that distinguishes all subsets in each tied group. Scaling the primary weights and adding the secondary weights realizes this order by positive weights.

**Theorem.** Every such order has at most

```math
T_m-1+2\left\lfloor\frac{2^{m+1}}3\right\rfloor
```

disjoint adjacencies, where $`T_0=T_1=1`$ and $`T_m=2T_{m-1}+T_{m-2}`$. The upper exponential base per weight is therefore $`\sqrt{1+\sqrt2}<\varphi`$. The number of primary sums with disjoint representations, counting the empty sum, is exactly $`(2^{m+1}+(-1)^m)/3`$. These bounds apply to the paired ternary primary order.

## Carry rules for equal primary sums

At position $`i`$, a subset chooses a digit $`d_i\in\{0,1,2,3\}`$. Its two bits record selection of $`3^i`$ and $`2\cdot3^i`$. Two subsets are disjoint exactly when the digits have no shared bit at any position. To represent the $`i`$th ordinary ternary digit $`t_i`$ of a target, an incoming carry $`c`$ and outgoing carry $`c'`$ must satisfy $`d_i+c=t_i+3c'`$. Both carries are zero or one.

For two disjoint representations of one target, write $`00`$ for two zero carries and $`01`$ for unequal carries, ignoring their order in this table. Starting from $`00`$, the carry transition possibilities are

| Incoming | Target digit 0 | Target digit 1 | Target digit 2 |
| --- | --- | --- | --- |
| $`00`$ | $`00`$ or $`01`$ | — | — |
| $`01`$ | $`01`$ | $`00`$ | $`00`$ |

For instance, at a zero digit, two zero carries can stay zero by choosing $`0,0`$, or split by choosing $`0,3`$. Two copies of digit $`3`$ share bits. With unequal carries the only allowed pair at a zero digit is $`0,2`$, which keeps the carries unequal. At a digit of one or two, unequal carries give the disjoint pairs $`1,0`$ or $`2,1`$ and both carries reset to zero. These cases also show that a pair of one carries is unreachable.

A target with disjoint representations is less than $`3^m`$, since their combined primary weight is at most the total $`(3^{m+1}-3)/2`$. Hence the carry pair must finish at $`00`$. Read the ternary digits from least to most significant. Each nonzero digit must immediately follow a nonempty run of zeros that starts at the beginning or just after the previous nonzero digit. Conversely, in each such run one may split the carries at a zero, keep them unequal until the nonzero digit, then reset. Thus the valid words consist of concatenated blocks $`0`$, $`01`$, and $`02`$. This parsing is unique because every nonzero digit must be paired with the zero immediately before it.

If $`A_m`$ counts the valid words, the first block gives $`A_m=A_{m-1}+2A_{m-2}`$, with $`A_0=A_1=1`$. This solves to $`A_m=(2^{m+1}+(-1)^m)/3`$, including the empty target.

## Adjacencies within one tied group

For a positive valid target, write its word as runs of zeros followed by nonzero digits, with any trailing zeros left over. In a run of length $`\ell`$ followed by a nonzero digit, one subset in a disjoint pair uses the ordinary digits, and the other starts a carry at one of the $`\ell`$ positions. The latter subset has digit $`3`$ at that position, digit $`2`$ until the following nonzero digit, and one less than the ordinary digit there. There is no split in the trailing zeros because the carries must finish at $`00`$.

Fix one carry starting position in each run. This gives two choices in every run, using ordinary digits or starting the specified carry. All combinations represent the same primary sum. A disjoint pair with these starting positions must choose opposite options in every run. Its two members have secondary sums adding to a constant, since together they use both options from each run. Switching every option reverses the strict secondary order on these combinations. Consequently only its middle edge can join opposite choices. An adjacency in the full tied group is still adjacent in this restricted order. Thus each choice of starting positions contributes at most one edge, and the number of edges in the group is at most the product of the run lengths.

Sum this product over valid words of $`m`$ digits, assigning the all-zero word a weight of one. Each run of $`\ell`$ zeros followed by a nonzero digit contributes a factor $`2\ell`$ to the count, where the factor of two chooses the nonzero digit. The trailing zero run contributes one for each length. The generating function for this sum is

```math
\sum_{m\ge0}T_m z^m
=\frac{1}{1-z}\left(1-\sum_{\ell\ge1}2\ell z^{\ell+1}\right)^{-1}
=\frac{1-z}{1-2z-z^2}.
```

This gives the stated recurrence. The all-zero group has one member, so $`T_m-1`$ bounds the total number of adjacencies within tied groups.

## Adjacencies between primary sums

The primary sums fill every integer from $`0`$ to the total. Ordinary ternary digits cover $`0`$ through $`3^m-1`$. Complements cover the reflected interval, and the intervals overlap. Thus an adjacency between groups must connect sums $`t`$ and $`t+1`$.

For disjoint representatives of these two targets, both targets are less than $`3^m`$. In fact $`2t+1`$ is at most the total, and $`t+1\ge3^m`$ would force $`2t+1\ge2\cdot3^m-1`$, exceeding the total. Adding one changes an initial run of digits $`2`$ to zeros and increases the next digit, which is $`0`$ or $`1`$. In this changed prefix, the two representation carries start at $`00`$ and must remain there. At digits with target pair $`(2,0)`$, the first subset uses digit $`2`$, so the second can only use digit $`0`$ among its two options $`0,3`$. At the final changed pair $`(0,1)`$ or $`(1,2)`$ the only disjoint options are the ordinary digits.

The remaining common suffix therefore starts and finishes at $`00`$, and can be any valid equal-target word. If its length is $`k`$, the changed prefix has two choices, one for each final changed digit. This gives exactly $`2\sum_{k=0}^{m-1}A_k=2\lfloor2^{m+1}/3\rfloor`$ possible smaller targets $`t`$. At most one edge crosses each boundary between tied groups, proving the theorem.

The number of individual ordered disjoint subset pairs with primary difference one is much larger. At one position the signed digit differences $`-3,-2,-1,0,1,2,3`$ have multiplicities $`1,1,2,1,2,1,1`$. If $`N_m(e)`$ counts ordered disjoint pairs of difference $`e`$, splitting off the least significant position sends $`(N_m(0),N_m(1))`$ to $`(N_m(0)+2N_m(1),2N_m(0)+N_m(1))`$. The initial pair is $`(1,0)`$, so $`N_m(1)=(3^m-(-1)^m)/2`$. The number of candidate boundaries has base $`2`$ per position, while the number of pairs across those boundaries has base $`3`$ per position.

The result bounds this primary order and every additive refinement of its ties. [Erdős problem #1100](https://www.erdosproblems.com/1100) asks for the unrestricted maximum.

The [higher-radix extension](RADIX.md) allows more binary coordinates per digit and gives a uniform upper bound even when the radix varies.
