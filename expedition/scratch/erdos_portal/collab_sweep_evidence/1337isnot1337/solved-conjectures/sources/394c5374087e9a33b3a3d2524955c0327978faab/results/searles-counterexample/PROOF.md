# An eight-atom order with 35 flippable pairs and 35 facets

[Result](README.md) · [@farilyaz’s original proof](https://github.com/1337isnot1337/solved-conjectures/blob/2d1ced07c07e7500dcd3c3911287368f01046e0d/research/searles-counterexample/README.md) · [Review](PUBLICATION-REVIEW.md)

## The assertion

Follow [Chevyrev, Searles and Slinko, Sections 2–3](https://www.pure.ed.ac.uk/ws/portalfiles/portal/153145907/Chevyrev2013_Article_OnTheNumberOfFacetsOfPolytopes.pdf#page=5).
An order is representable if the subsets of $[n]$ are ordered strictly
by sums of positive weights. Normalizing the weights to sum to one does
not change the order. The corresponding region of the probability simplex
consists of the positive vectors giving this order. Call its closure the
chamber.

Write $A\prec B$ for an increasing pair of subsets. It is **flippable** if
$A$ and $B$ are disjoint and, for every $D$ disjoint from their union,
$A\cup D$ immediately precedes $B\cup D$. This includes $D=\varnothing$.
A flip reverses all these comparisons together.

Let $m(n)$ be the largest number of flippable pairs of a representable
order, and $M(n)$ the largest number of facets of a chamber. We prove

```math
M(8)\ge 35,\qquad m(8)\ge 35.
```

Both contradict the proposed value $F_9=34$, with $F_1=F_2=1$.

## The certificate

Take $w=(35,73,96,143,192,402,420,804)$. Encode a subset by a mask
in which bit zero is the first atom. The [table](witnesses.csv) has
one row for each disjoint pair to flip. A row gives the two masks,
smaller sum first, and an eight-coordinate positive integer vector $u$
for the new order.

Here are the finite checks in [the original verifier](verify.py).

1. Compute the list of sums indexed by masks. Start at the one-term
   list containing zero. For each weight append a copy of the current
   list increased by that weight. The final 256 sums are distinct.
   Sort the masks by sum and record their ranks.
2. Take consecutive masks with disjoint bits. For every submask of
   their unused bits, adjoin that submask to both and check that the
   ranks still differ by one in the same direction. Exactly 35 pairs
   pass. They agree exactly with the rows of the table.
3. For each row, starting afresh from the original order, swap the
   endpoints of every translated pair. These swaps have disjoint
   positions, since intersecting an endpoint with the original union
   identifies its side, and the remaining bits give its translate.
   Verify by sorting that $u$ gives exactly the swapped order with
   no ties. All 35 resulting orders are distinct.

For example, the first row compares masks 23 and 32, of weights
$35+73+96+192=396$ and $402$. Three atoms are unused, so all eight
common translates must be consecutive. The row gives
$u=(16,32,42,62,84,173,182,348)$. The two sums become $174$ and $173$.

## Facets

For a row $(A,B,u)$ write $d$ for the indicator of $B$ minus the
indicator of $A$. Every translate has the same comparison normal $d$.
Conversely, every comparison with this oriented normal is one of the
translates, by cancelling common atoms. Swapping disjoint adjacent
pairs changes just those comparisons. Thus $d\cdot w>0$ and
$d\cdot u<0$, and all other comparison hyperplanes leave $w,u$ on
the same strict side.

Normalize the positive vector

```math
p=-(d\cdot u)w+(d\cdot w)u
```

to have sum one. It lies on the indicated hyperplane, and every other
comparison remains strict there. For the first row one can use $w+6u$
before normalization. A relatively open neighborhood in the wall
inside the simplex therefore belongs to the chamber. Since the wall
separates the two normalized orders, this is a facet. The 35 normals
are primitive, distinct and oriented to have positive product with $w$.
Their hyperplanes remain distinct on the simplex, since scaling its
relative interior gives the whole positive orthant. This proves the
required lower bound. The [independent verifier](check_walls.py)
also tests these points directly.

For the exact facet count of this chamber, Proposition 1 of the source
counts representable flips and allows one additional boundary facet if
the empty set and the lightest singleton are flippable. This pair fails
the test in step 2. Thus there are exactly 35 facets. No maximality
claim for this chamber is needed.

Run the two checks from this directory with Python 3.12 and assertions
enabled. Both use only the standard library.

```sh
python3 -I -B verify.py
python3 -I -B check_walls.py
```
