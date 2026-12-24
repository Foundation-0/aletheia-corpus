# Packing through independent colour classes

The [cycle](CYCLE-FACTORS.md) and [forest](FORESTS.md) arguments allow arbitrary red graphs under the degree bound. Here a colouring of red lets us allow **any** bounded-degree quotient, including expanders. We can even dispense with the matching requirement on each interface.

**Theorem.** Let $`s\ge32`$, $`L\ge s+2`$ and $`D\ge1`$ be integers and let $`A\ge16(D+1)`$ be an integer. Suppose a simple red graph on $`Ls`$ vertices has maximum degree at most $s$ and admits a proper colouring with $k$ colours, where

```math
4(A+1)(D+1)k\le L.
```

Partition a simple blue graph of the same order into $L$ clusters of size $s$. The interiors are arbitrary. Assume its cluster quotient has maximum degree at most $D$ and each blue vertex has at most $`\lfloor(A-10)/2\rfloor`$ neighbours outside its own cluster. Then there is a bijection sending all blue edges to red nonedges.

At $`L=s+2`$ this allows a number of colours linear in $s$ for fixed $D$ by taking $`A=16(D+1)`$. The equal-cap BEC case occurs when the two maximum degrees are $s$, since $`(s+1)^2=Ls+1`$. The theorem itself does not require the blue degree cap $s$, any parity condition, or any balance among the colour classes.

## Keep whole pools available for the final matching

A pool will consist of vertices of a single red colour. Suppose it has $`as`$ vertices with $`a\ge A-10`$, and we have given it any $a$ whole blue clusters. We can label **all** their positions together, whatever the labels in earlier clusters outside this pool.

Indeed each position has at most $`\lfloor(A-10)/2\rfloor`$ neighbours in earlier clusters, each excluding at most $s$ red vertices. Conversely each red vertex has at most $s$ red neighbours already used, each excluding at most $`\lfloor(A-10)/2\rfloor`$ positions. The allowed bipartite graph has minimum degree at least $`as-(A-10)s/2\ge as/2`$ on both sides. Hall's condition follows since sets up to half the order have enough neighbours and larger sets meet the neighbourhood of every opposite vertex. There are no red edges inside the pool. This is why we can leave the division of its vertices among clusters until this matching.

It suffices to partition red into such pools and at most $`L/(D+1)`$ additional independent blocks of size $s$. Give those blocks mutually nonadjacent quotient positions, available greedily, and label them first. Assign the remaining positions in whole clusters according to the pool sizes and use the preceding argument one pool at a time.

## Form the blocks

Split each colour into disjoint pools of size $`As`$ with a remainder smaller than $`As`$. Their total number $m$ satisfies

```math
L/A-k\lt m\le L/A,\qquad k\le L/(8A).
```

From each remainder fix as many whole blocks of size $s$ as possible. Divide any leftover into at most two nonempty batches of size at most $`\lfloor s/2\rfloor`$. Complete each batch to a block with vertices from a different, previously unused pool. To see this is possible, there are still more than $`L/A-3k\ge5L/(8A)`$ untouched pools. If each had fewer than $s$ vertices avoiding the batch, the batch would have more than $`5L(A-1)s/(8A)>s^2/2`$ neighbours, impossible. We have fixed at most $`(A+1)k`$ blocks and taken at most $s$ vertices from any pool.

## Pass the remainders along a path

Join two pools if there are at most $`3A^2s`$ red edges between their **original** vertex sets. A pool misses at most $`s/(3A)`$ other pools since its total degree is at most $`As^2`$. As $`m>7L/(8A)`$ and $`L/A\ge8`$, we have $`m-1>2s/(3A)`$. The minimum degree is therefore at least $`m-1-s/(3A)>(m-1)/2`$, hence at least $`m/2`$ by integrality. Order the pools along a Hamilton path by Dirac's theorem.

Visit each pool except the last in order, using only the next pool for fillers. At each visit let $r$ be the current size modulo $s$, with $`0\le r<s`$. If $r=0$ move on. Otherwise choose $r$ vertices with the fewest neighbours in the next pool. The current pool still has at least $`(A-9)s`$ vertices since it has been used for fillers at most once along the path, at a cost of at most $`8s`$ as shown below. At least $`(A-10)s`$ vertices have degree at least that of the last one selected. Consequently each selected vertex has degree into the next pool at most

```math
\frac{3A^2}{A-10}\le\frac{48A}{11}.
```

Divide these $r$ vertices into at most eight nonempty batches of size at most $`\lceil s/8\rceil\le 5s/32`$. Each batch excludes at most $`15As/22`$ vertices from the next pool. Even after all earlier batches at this visit, that pool has at least $`(A-9)s`$ vertices, leaving at least $`(7A/22-9)s\ge13s/11`$ eligible fillers since $`A\ge32`$. Complete each batch to an independent block of size $s$. This costs at most $`8s`$ fillers in total and leaves the current pool divisible by $s$.

The last pool is divisible by $s$ because all other parts are. Every pool retains at least $`(A-10)s`$ vertices. The number of fixed blocks is at most

```math
(A+1)k+8m\le \frac{L}{4(D+1)}+\frac{8L}{A}
\le\frac{3L}{4(D+1)}.
```

This completes the partition and the proof.

## Scope and checks

The [moving-colour construction](https://github.com/1337isnot1337/solved-conjectures/blob/a7944996af05e6a611f10e0061a6adff35ccbfde/research/bec-small-chromatic-red-arbitrary-quotients.md) and [sequential remainder transfer](https://github.com/1337isnot1337/solved-conjectures/blob/d9d93e25cac5ba2cb484d1f7799dfd105f1ee61a/research/bec-square-root-red-chromatic-number.md) in Cinna Davis's research programme supply the starting ideas. The latter permits $`\sqrt{s}/(10000(D+1))`$ colours for matching interfaces. Ordering equal pools by their original edge counts bounds the expense of each transfer by a constant number of blocks. Matching all positions of a pool together removes the random partition and repair step.

This is a written structural partial with [finite checks](check_pools.py) and a [source and review record](AUDIT.md#colour-pools). It leaves unrestricted BEC open.
