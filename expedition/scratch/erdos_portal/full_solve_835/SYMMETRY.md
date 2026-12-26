# How much ground-set symmetry could a 17-colouring have?

**Proposition.** If a full colouring in #835 exists at \(k=16\), its group
\(G\) of point permutations that map colours to colours acts faithfully on
the colours. Its order belongs to \(\{1,3,5,7,15,17,21\}\). In particular,
if the colours form a single orbit, the group is exactly cyclic of order 17.
These are necessary conditions, not a list of realized groups.

Here a point permutation \(g\) is in \(G\) if there is a single permutation
\(\sigma_g\) of the palette such that \(c(gB)=\sigma_g(c(B))\) for **all**
blocks \(B\). Every colour occurs, so this defines a group action. Write
\(G_0=\ker(\sigma)\). Complementing a 16-set is not a point permutation.
The proposition is about the symmetry of a **whole partition**, not the
automorphism group of one constituent Steiner system.

## 1. The colour-fixing kernel, for general k

For a colour \(i\), let \(d_i(U)\) be the number of its blocks containing
\(U\). When \(s=|U|<k\), every \((k-1)\)-set has a unique extension of that
colour. Double counting gives
\[
 (k-s)d_i(U)=\binom{2k-s}{k-1-s}.
\]
In particular \(d_i(U)\) is independent of \(i\).

**Lemma.** If \(g\in G_0\) has prime order \(p\), then it moves every point,
\(p\mid k\), and \(k/p\equiv-1\pmod p\).

*Proof.* Let \(g\) have \(a>0\) cycles of length \(p\) and \(f=2k-pa\)
fixed points. The feasible counts of moving points in a \(k\)-set are all
integers in \([\max(0,k-f),\min(k,pa)]\). If \(f>0\), this interval contains
two consecutive integers: its length is \(\min(k,pa,f)>0\) since \(pa+f=2k\).
Choose a count not divisible by \(p\). If \(f=0\) and \(p\nmid k\), simply
use the count \(k\). In either case take as many whole cycles as possible,
then a nonempty proper consecutive segment of one further cycle, and fill
the rest with fixed points. This \(B\) and \(gB\) meet in exactly \(k-1\)
points. They cannot have the same colour. Thus \(f=0\) and \(k=pm\).

Now \(g\) has \(2m\) cycles. Let \(U\) consist of \(m-1\) whole cycles.
There are exactly \(m+1\) **invariant** \(k\)-sets containing \(U\), each
obtained by adding one further cycle. Within any one colour the noninvariant
extensions of \(U\) come in orbits of length \(p\). The number of invariant
extensions in each colour is therefore congruent, modulo \(p\), to the
same \(d_i(U)\). There are \(pm+1\equiv1\bmod p\) colours; summing shows
that this common residue is \(m+1\bmod p\). If it is nonzero, every colour
requires at least one of only \(m+1<pm+1\) invariant extensions. This
contradiction proves the lemma. \(\square\)

At \(k=16\) the only prime dividing \(k\) is 2, and \(16/2=8\) is not
\(-1\bmod 2\). By Cauchy's theorem \(G_0=1\). More generally the kernel
is trivial whenever every prime divisor of \(k\) divides it to at least
the second power. There need not be any nonidentity symmetry to start with.

## 2. Excluding involutions at k=16

This is the \(k=16\) special case of Yi Yu's involution obstruction
([December 2026 note](https://doi.org/10.5281/zenodo.24702045)).
Here is the argument so the order bound does not depend on accepting a
search result or a preprint on trust.

First, complements have the same colour. For each 16-set \(B\), the
indicator that \(B^c\) has colour \(i\) is
\(\sum_{U\subseteq B}(-1)^{|U|}d_i(U)\) by inclusion-exclusion. The proper
subset terms do not depend on \(i\), and the last term is the indicator
for \(B\), with positive sign. The difference of the two indicators is
constant across colours and sums to zero.

Suppose an involution interchanges \(a\) point pairs and fixes \(f=32-2a\)
points. For any invariant 15-set \(T\), the bijection
\(x\mapsto c(T\cup\{x\})\) identifies the action on the 17 points outside
\(T\) with the action on the colours.

- If \(f\ge4\), put \(j=\min(a,7)\). Both \(j\) and \(j-1\) pairs can be
  completed to invariant 15-sets using fixed points: the fixed counts
  are \(15-2j\) and \(17-2j\). These force two different numbers of
  transposed colour pairs.
- If \(f=2\), name the fixed points \(u,v\). A 15-set of seven pairs plus
  \(u\) leaves exactly one fixed colour \(i\); all invariant 16-sets must
  have that colour. A set consisting of \(u\) and one point from each of
  the 15 pairs cannot have colour \(i\): applying the involution and then
  complementing replaces only \(u\) by \(v\). Yet inclusion-exclusion
  counts a positive number of such sets of colour \(i\). Indeed, start
  with sets containing \(u\) and avoiding \(v\), and exclude full pairs.
  For \(j\le6\) prescribed full pairs the contribution before signs is
  \(1/17\) of the all-colour count, by the formula for \(d_i\) (subtract
  sets also containing \(v\)). For \(j=7\) the count of this colour is
  zero: the unique completion of the 15 prescribed points is \(v\).
  The all-colour count for those seven pairs is 16. Larger \(j\) contribute
  zero. Hence 17 times the desired count is
  \(2^{15}-(-1)^7\,16\binom{15}7>0\), a contradiction.
- If \(f=0\), let \(T_i\) count colour-\(i\) transversals of the 16 pairs,
  and \(U_i\) count colour-\(i\) unions of eight pairs. Excluding full pairs
  by inclusion-exclusion, \(T_i-U_i\) is independent of \(i\): the
  eight-pair term has positive sign and all lower terms are balanced.
  Its value is \((2^{16}-\binom{16}{8})/17>0\). Thus every colour occurs
  on a transversal, which is sent to its complement. The involution fixes
  every colour, contrary to Section 1.

Consequently \(|G|\) is odd.

## 3. Odd prime cycle types

For a prime order \(p\), write \(a\) for its number of moving point cycles
and \(b\) for its number of moving colour cycles. If \(j\) cycles can lie
in an invariant 15-set, the bijection outside that set forces \(b=a-j\).
Thus for **every** \(0\le j\le a\) with \(0\le15-pj\le32-pa\) this
equality must hold. With \(1\le a\le\lfloor32/p\rfloor\) and
\(0\le b\le\lfloor17/p\rfloor\), the complete arithmetic table after
this test is as follows (`symmetry_sieve.py` reproduces it).

| \(p\) | \(a\) | fixed points | \(b\) | fixed colours | further test |
|---:|---:|---:|---:|---:|---|
|3|10|2|5|2|survives|
|5|6|2|3|2|survives|
|7|4|4|2|3|survives|
|11|2|10|1|6|odd slice|
|13|2|6|1|4|odd slice|
|17|1|15|1|0|survives|
|19,23,29,31|1|\(32-p\)|0|17|nontrivial kernel|

For 11 and 13, fix one whole moving cycle and adjoin \(r=16-p\) of the
\(2r\) fixed points. The resulting 16-sets are invariant; only the \(r+1\)
fixed colours are available. This would properly colour \(J(2r,r)\) with
\(r+1\) colours, for \(r=5\) or \(3\). Fix \(r-2\) points of that slice.
The remaining two points of a block define an edge of \(K_{r+2}\). At
each vertex all \(r+1\) incident edges must use different colours, so
each colour is a perfect matching on an odd number of vertices. Impossible.

## 4. From element types to an order bound

Write \(s_p\) for the number of moved points. For \(p=3,5,7,17\) it is
respectively \(30,30,28,17\), and in no case does \(p^2\mid s_p\).
No subgroup of order \(p^2\) exists. In the cyclic case the \(p\)-th
power of a generator moves only points in \(p^2\)-cycles, a multiple of
\(p^2\). In the elementary abelian case every nonidentity element has
\(f_p=32-s_p\) fixed points, so Burnside's orbit count is
\(f_p+s_p/p^2\), not an integer. The subgroup theorem for finite
\(p\)-groups now shows that \(|G|\) divides \(3\cdot5\cdot7\cdot17\).

If elements of distinct prime orders \(p,q\) commute, their common moved
points form orbits of size \(pq\): their cyclic product has trivial
stabilizer on a point moved by both. The support sizes show that 5 and 7
cannot commute (overlap is positive but \(35>32\)), nor can 17 commute
with any of the other three.

If \(P\) has order 17, its normalizer centralizes it since
\(|\operatorname{Aut}(C_{17})|=16\) and \(G\) is odd. Hence its normalizer
is just \(P\), by squarefreeness and the commuting obstruction. The
Sylow count \(|G|/17\) divides 105 and is \(1\bmod 17\), hence is 1 or
35. In the latter case \(|G|=595\); the number of Sylow 7-subgroups
divides 85 and is \(1\bmod7\), so is 1 or 85. The 85 case is impossible:
the 35 subgroups of order 17 already contribute 560 nonidentity elements.
A unique 7-subgroup would be centralized by a 5-element since
\(5\nmid|\operatorname{Aut}(C_7)|\), also impossible. Thus \(|G|=17\).

Without 17, an order divisible by both 5 and 7 could only be 35 or 105.
In order 35 the 7-subgroup is normal. In order 105 the Sylow counts
for 7 and 5 are respectively \(1\) or \(15\), and \(1\) or \(21\).
They cannot both be large since \(15\cdot6+21\cdot4>104\). Either
normal subgroup forces commuting 5- and 7-elements (neither prime
divides the other's prime-minus-one). This proves the asserted order
list. In fact cyclic order 21 is also impossible: commuting 3- and
7-elements would have between 26 and 28 common moved points, not a
multiple of 21.

For a ground group of order at most 21 there are at least
\(\lceil\binom{32}{16}/21\rceil=28,622,876\) orbits of blocks. Even
allowing complementation gives at least 14,311,438. These are bounds on
orbit representatives, **not** lower bounds on the resources of all
possible algorithms or a contradiction to existence.
