# Poset balance: exact transfer along a chain of single-pair seams

**Scope.** A finite structural criterion for exact one-third balance, with an exact transfer formula. The blocks may have arbitrary size and width. This does not settle the 1/3–2/3 conjecture. Direct written self-audit only; no independent review, formalization, or priority claim.

## Canonical seam chains from nonpendant incomparability bridges

Let the incomparability graph be connected. An edge whose deletion separates two components each having at least two vertices always supplies a single-pair seam across an ordinal cut. In fact, call the endpoints x in A and y in B. For any b in B other than y, every vertex of A is comparable with b. The orientation of those comparisons is constant on the connected incomparability graph of A: two incomparable adjacent vertices cannot lie on opposite sides of b by transitivity. Dually every a in A other than x compares in one direction to all of B. Choose a and b other than the respective marked endpoints; their comparison fixes the same cross orientation for all pairs except x,y. Orient the cut so this direction is from A to B.

All these oriented cuts have nested earlier sides. If two earlier sides were not nested, choose a in the first but not the second, and b in the second but not the first. The two cuts prescribe opposite comparison directions for a,b; hence a,b would have to be the unique exceptional incomparable pair of both cuts. Distinct bridges cannot have that same pair. The nested sides therefore give an ordered partition into successive differences. All interblock pairs are forward except the bridge pair at each adjacent seam: any incomparable pair spanning two seams would have to be the exceptional pair at both. These ordered blocks are exactly the components left after removing the nonpendant bridges. In particular, if an end block of this canonical chain has a half-balanced pair, then the full poset has a golden partition. A bridge with a singleton on one side is not covered by this standalone orientation proof.

## Model and extension correspondence

Partition a finite poset into an ordered sequence of nonempty blocks. Across nonadjacent blocks every earlier element precedes every later element. Across adjacent blocks i and i+1 the only missing comparison is the pair x_i,y_(i+1), with x_i in block i and y_(i+1) in block i+1. All other cross pairs are forward. The marked x_i is necessarily maximal in its block and y_(i+1) minimal in the next: an internal comparison beyond either would make the missing pair comparable by transitivity.

An extension is determined exactly by independent internal extensions and a subset of seams to invert, subject to two conditions. An inverted seam needs x_i last and y_(i+1) first in their internal extensions; no two selected seams may share a marked element. To see necessity, if y_(i+1) precedes x_i all other vertices of block i still precede y_(i+1), and x_i precedes all other vertices of block i+1. A second selected seam sharing the same element would reverse a pair of elements in nonadjacent blocks, which is impossible. Conversely from the concatenated internal orders swap the two adjacent vertices at every chosen seam. They are disjoint pairs of adjacent positions, so the swaps commute, and each reverses only its designated incomparable pair. This yields the required bijection.

Every seam is inverted with probability at most one half: deleting it from a selected seam set is an injection into the configurations where it is not inverted, preserving the internal orders. In particular any seam inverted with probability at least one third itself gives a balanced pair.

## Exact local transfer

Fix an internal block and write L for the indicator that its left marked vertex is first in the internal order, R for the indicator that its right marked vertex is last. The distribution of its internal extension, relative to the uniform internal distribution, has weights proportional to

```math
1+\alpha L+\beta R+\alpha\beta LR
```

if the two marked vertices are distinct, and weights proportional to $`1+\alpha L+\beta R`$ if they coincide. Here alpha and beta lie between zero and one; at an absent seam the corresponding coefficient is zero. For proof, hold this block's extension fixed and count configurations on each side. On the left let M_0 count configurations with the adjacent seam absent, and M_1 count those same configurations available for adding that seam at the left endpoint. Then its total contribution is M_0 times $`1+\alpha L`$, where alpha equals M_1/M_0. The other side gives the analogous beta. The sides combine independently except that if the two marks coincide, one cannot select both. This omits exactly the product term. No independence of the two endpoint indicators inside the block has been assumed.

## A sufficient exact balance condition

Suppose an internal block has a comparison that is exactly half-balanced in its uniform internal extensions and is still half-balanced conditioned on its left mark being first (if the conditioning event has positive probability). Then the full poset has a one-third-balanced pair. The same statement holds with the right-last condition instead.

If the right seam is inverted with probability at least one third, use the seam itself. Otherwise condition on the right seam not being inverted. The internal block is then weighted only by (1+\alpha L), in which both summands give the chosen direction probability one half by assumption. Including the complement of this conditioning can reduce either order probability only to one half times the probability of no right inversion, which is at least one third. For a block at the left end the left condition is vacuous. In particular an end block containing any half-balanced pair suffices, with no assumptions on the other blocks. When an automorphism of an interior block exchanges a pair and fixes its left mark, that supplies both half-balance conditions, even if the right seam breaks that symmetry globally.

There is also a simple independent boundary case: if the first two blocks are singletons, the first seam inverts with conditional probability one half when the second seam is absent, and never inverts when the second is present. Hence its unconditional probability is one half times one minus the second seam's inversion probability. If the second seam is balanced use it; otherwise, since every seam probability is at most one half, the first lies between one third and one half. If the second seam does not exist, take its probability as zero. The mirror case at the right end follows by duality.

## The same sufficient conditions give a golden partition

The half-side condition supplies a golden partition in the sense of [Peczarski](https://cdm.ucalgary.ca/article/download/62349/46785/178291), not merely one balanced comparison. Write rho for the probability of the right-seam inversion in that argument; it lies in [0,1/2]. Conditional on no right inversion, the chosen within-block comparison is half-balanced as above.

If rho lies in [1/3,1/2], compare the right-seam pair first. The no-inversion branch has mass 1−rho, and the half-balanced comparison splits it into equal halves, so the first and second remaining masses sum to at most (3/2)(1−rho)≤1. The inverted branch already has mass at most one half, so any second comparison satisfies the sum condition. If instead rho<1/3, make the within-block comparison first and the seam comparison second. Each first outcome contains no-inversion mass A=(1−rho)/2 and some inverted mass b≤rho≤A. Its two successive worst remaining masses sum to (A+b)+A≤1. The dual criterion is symmetric.

If the first two blocks are singletons and a third block exists, their two seam inversions are mutually exclusive. Let p_1,p_2 be the inversion probabilities and y the left-marked element of the third block. The two exterior orders of the triple (first singleton, second singleton, y) have masses p_1 and p_2, both at most one half. The middle order has mass 1−p_1−p_2=p_1 by the end formula. This is Peczarski's balanced-triple criterion and gives a golden partition. If there are just two singleton blocks, the first comparison halves the possibilities immediately. The right-end assertion follows by duality.

The all-singleton instance is the classical Fibonacci-poset seam description; see [Aires–Chan–Pak–Panova, §§1.3 and 4](https://arxiv.org/abs/2609.30888v2), crediting Brightwell and Brightwell–Felsner–Trotter. The formula here allows arbitrary ordered blocks behind these single-pair seams, and isolates sufficient balance criteria rather than claiming that every such block chain is solved. Compare the [chain-star cut result](CHAIN-STAR-SEAM.md) for a more general single seam. No novelty is claimed for the Fibonacci special case.

[Immutable research checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/a0dc8478f11e4317ff6be6a7fe961cd46ce1eabc/research/one-third-two-thirds-single-pair-seam-chain.md).
