# Erdos problem 628: Tihany splits in Schrijver graphs and circulants

**Status: partial, unsolved.** There is a split for every admissible pair in every Schrijver graph and Kneser graph. For the open pair $(4,4)$, there is also a split in every even-order Cayley graph of chromatic number seven, and there is no counterexample among circulants on at most 43 vertices. The first result has a short proof with no finite cutoff. The last result uses exhaustive certificates. Neither gives a reduction of all graphs to one of these families.

## Statement and prior art (2026-12-18)

For a finite simple graph $G$, put $k=\chi(G)$. Assume $\omega(G)<k$, $s,t\ge2$, and $s+t=k+1$. Is there $A\subseteq V(G)$ with $\chi(G[A])\ge s$ and $\chi(G[V(G)\setminus A])\ge t$? This is exactly the [problem-page question](https://www.erdosproblems.com/628): inducing on the vertices of two disjoint subgraphs and assigning the unused vertices to either side cannot decrease either chromatic number. The [teorth registry](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) has `falsifiable` for #628; the [Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/628.lean) distinguishes the open main declaration from solved variants.

- [Song's survey](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2022/02/Survey_V1.pdf) gives the unrestricted pairs, up to interchange, $(2,2),(2,3),(2,4),(3,3),(3,4),(3,5)$. **There is no blanket result for $s\le3$.** The first open pair overall is $(2,5)$, the six-chromatic double-critical branch. With both parts at least three, $(4,4)$ and $(3,6)$ are open at $k=7$. The reported [order-13 census](https://github.com/bitterlemma/erdos-628) is about the double-critical branch, not every split at order 13.
- Balogh, Kostochka, Prince and Stiebitz prove the conjecture for quasi-line graphs and graphs with independence number two; line graphs are included, and the line-graph case also has a proof by Kostochka and Stiebitz. Brown and Jung give $(3,3)$. [Song's 2026 paper](https://arxiv.org/abs/2607.20376) treats even-hole-free graphs. Recent reports on [$(4,4)$ with independence number at most three](https://airr.science/papers/ARR-2026-46S8X3NY7391MBKW/) and [$(4,5)$ with the same restriction](https://github.com/lluiseriksson/erdos-lovasz-tihany-4-5-alpha-3-lean4) are also restricted; their Lean builds were not needed or replayed here.
- Both #628 dossier entries (`../WAVE2_FULL_SOLVE_TARGETS.md` and `.json`) were checked. Their public-source audit is dated 10:12 UTC. A fresh read of the [humanfia/math index](https://github.com/humanfia/math) found other numbered projects and the unit-distance projects, not #628. The current [1337isnot1337 contents](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md) did not list a Tihany resolution; the dossier also checked its untruncated tree. The dossier checked all 194 public [0thernes repositories](https://github.com/0thernes?tab=repositories) by tree: the formal-conjectures fork carried statement files and the open-math-agents tree was truncated. A fresh public issue/PR search for `user:0thernes "Tihany"` gave zero hits. The [problem discussion](https://www.erdosproblems.com/forum/thread/628) and the bounded repository checks revealed no complete resolution. This is a dated negative finding, not an assertion about private work or the contents of every unnamed file.

## All pairs for Schrijver and Kneser graphs

Let $SG(n,r)$ have as vertices the stable $r$-sets of a cyclically ordered $n$-set; two graph vertices are adjacent when their sets are disjoint. A stable set contains no consecutive ground points, including across the wraparound. The Kneser graph $KG(n,r)$ drops the stability condition. We use [Schrijver's theorem](https://ir.cwi.nl/pub/9898): for $n\ge2r$, both chromatic numbers are $n-2r+2$.

**Packing.** Let $r,s,t\ge2$ and $n=2r+s+t-3$. Then $SG(n,r)$ contains vertex-disjoint induced copies of $SG(2r+s-2,r)$ and $SG(2r+t-2,r)$.

**Proof.** Arrange four nonempty consecutive blocks in cyclic order

$$X,\ P,\ Y,\ Q,\qquad |X|=1,\quad |P|=s-1,\quad |Y|=2r-2,\quad |Q|=t-1.$$

Delete $Q$ and close the remaining points into a cycle in their inherited order. Its stable $r$-sets form the first copy. Delete $P$ instead to get the second. Every adjacency of the original ground cycle whose endpoints survive remains an adjacency in the shortened cycle. Thus being stable in a shortened cycle implies being stable in the host. Disjointness of two sets has not changed, so each copy is induced.

A vertex belonging to both copies would be an $r$-set contained in $X\cup Y$. Inside $Y$ it must avoid consecutive pairs. The deletion of $P$ also makes the point of $X$ consecutive to the **first** point of $Y$; deletion of $Q$ makes it consecutive to the **last**. Together these constraints are the edges of the odd cycle $C_{2r-1}$ on $X\cup Y$. Its independence number is $r-1$, so there is no common graph vertex. This works already at $r=2$, when that cycle is a triangle. The two shortened cycles have the claimed lengths. $\square$

Their chromatic numbers are exactly $s$ and $t$. Both copies are also induced in $KG(n,r)$, so assigning the remaining vertices arbitrarily proves the split there as well. Rank one gives complete graphs, which fail the hypothesis $\omega<\chi$; when $n<2r$, no pair of $r$-sets is disjoint and no relevant chromatic number occurs. The argument uses an established chromatic-number theorem; no priority claim is made for the packing consequence. In particular it applies to the triangle-free examples $SG(2r+5,r)$ and $KG(2r+5,r)$ for every $r>5$, not only to examples with an easy four-clique.

## A lift through the ordinary Mycielski construction

Let $M(H)$ consist of original vertices $v$, independent shadows $v'$ adjacent to the original neighbours of $v$, and an apex adjacent to all shadows. Then $\chi(M(H))=\chi(H)+1$: use the original colouring on the shadows and a fresh colour on the apex. Conversely, in any colouring, recolour each original using the apex colour with the colour of its shadow. Those originals were independent, and each shadow sees all the original neighbours, so this gives a colouring of $H$ without the apex colour.

If $H$ splits into thresholds $(s-1,t)$, use the first part, its shadows and the apex for $M(H[A])$, and keep the second part on originals. The thresholds become $(s,t)$. The other coordinate lifts symmetrically. If instead $H$ contains a clique of size $s+t-2$, divide its originals into sets of sizes $s-1$ and $t-1$; each receives one shadow from the other set. This gives disjoint cliques of sizes $s$ and $t$ without using the apex.

Consequently every ordinary Mycielskian at the required chromatic number satisfies $(4,4)$ and $(4,5)$: its base either has a clique of full chromatic number or satisfies the known $(3,4)$ or $(3,5)$ theorem respectively. This does not assert the same lift for arbitrary generalized Mycielski constructions.

## What a general obstruction would require

Write $\mathcal F_j$ for the inclusion-minimal vertex sets inducing chromatic number at least $j$, and call a set meeting every member a *transversal*. At $k=s+t-1$, nonsplitting is equivalent to $\mathcal F_t$ being exactly the family of minimal transversals of $\mathcal F_s$.

Indeed, a transversal $T$ has $\chi(G-T)\le s-1$, so $\chi(G[T])\ge t$ by subadditivity. Conversely, under nonsplitting every set of chromatic number at least $t$ is a transversal. These two upward-closed families therefore coincide, as do their minimal elements. In reverse, equality of the minimal families precludes a disjoint pair. For $(4,4)$ the family must equal its own minimal-transversal family. This is a restriction, not a contradiction: $K_7$ has exactly this property, and is excluded only by the clique hypothesis.

Two consequences for symmetric graphs:

1. If an automorphism interchanges two complementary sets $A,B$, then $\chi(G)\le2\chi(G[A])$. In particular an automorphism all of whose cycles have even length yields an $(s,s)$-split whenever $\chi(G)\ge2s-1$: take alternating points in each cycle. Every Cayley graph on a finite group of even order has such an automorphism, left translation by an involution (in the right-generator convention).
2. In an undirected abelian Cayley graph, both $x\mapsto u+x$ and $x\mapsto u-x$ are automorphisms. If $W$ induces chromatic number at least $s$ and there is no $(s,s)$-split, then $W-W$ and $W+W$ must **each** be the entire group. Otherwise a translated or reflected copy misses $W$. In particular $|G|\le |W|(|W|+1)/2$ from the unordered sums with repetition. A four-clique in such a graph of order greater than 10 therefore gives two disjoint four-cliques.

## Exact odd-order circulant search

**Finite theorem.** For each odd $11\le n\le43$, every simple undirected circulant on $\mathbb Z/n$ is six-colourable or contains two vertex-disjoint induced subgraphs of chromatic number at least four. These alternatives need not be exclusive. Together with the even-order argument, there is no $(4,4)$ counterexample among circulants through order 43, or at *any* even order.

For the remaining small odd orders $n\le9$, a noncomplete circulant misses some nonzero distance $d$ (apart from the trivial one-vertex case). In its complement the step $d$ gives $g=\gcd(n,d)$ cycles, each of odd length at least three. Match all but one vertex per cycle, assigning one colour per matched pair and per unmatched vertex in the original graph. This takes $(n+g)/2\le2n/3\le6$ colours. Complete graphs are inadmissible.

For the census the bit $d-1$ denotes distance $d$, $1\le d\le\lfloor n/2\rfloor$. Every one of the **4,194,272 labelled distance sets** at the 17 odd orders is covered. This is not a count up to graph isomorphism. Exactly **221,591** are four-clique-free. The finite proof uses three sorts of evidence:

- Six distances realised by a four-clique, not necessarily distinct, certify a split on every supermask by the reflection argument. Translating one clique vertex to zero suffices to find all such masks.
- A `C` row gives a six-colouring. Its mask consists of *all* distances not realised by any pair of like-coloured vertices. The row proves six-colourability on every submask.
- A `W` row gives a support mask and a set $W$ disjoint from $-W$. Exact rejection of a three-colouring on that support certifies two disjoint reflected copies on every supermask. The witness vertices need not be a consecutive interval. A failure to find a witness is never accepted as evidence of nonsplitting.

The frozen `n11.cert` through `n43.cert` contain 4,346 colour rows and 958 reflection rows. `search.py` constructs covers; its short colouring budget selects which proof to try next, not which graphs to discard. The replay uses no budget as a colouring verdict and does not trust the generator's counts.

**An eligible graph, not a counterexample.** On $\mathbb Z/29$ take distances $\{3,6,7,11,13,14\}$. Both oracles give $\chi=7,\ \omega=3$. One seven-colouring has classes

```
{0,5,9,17}     {3,4,8,12,13}   {2,6,7,11}      {1,20,21,25}
{10,14,15,19}  {18,22,23,27}    {16,24,26,28}
```

The set $W=\{6,8,10,12,14,20,22,24,26,28\}$ is not three-colourable even on support mask `13408`, a submask of the graph's `13412`. Its negative consists of odd residues disjoint from it; $W$ and $-W$ give the split. This is why testing just one half-interval and recording failure would have been wrong. This graph passes the required chromatic and clique hypotheses; the explicit split is what eliminates it.

## Verification and limits

`oracle_a.py` and `oracle_b.py` share no project code. They read the same certificates and independently derive graph edges, clique supports, chromatic decisions, and coverage. A closes the two directions of the Boolean lattice with bit operations and checks non-colourability by backtracking on vertex colours. B builds clique supports from the four clockwise gaps, visits four-clique-free distance sets by increasing generators, and checks non-colourability by exact covers with independent sets. They also verify the order-29 example and independently test the two Schrijver embeddings on 60 parameter triples ($2\le r\le5$, $2\le s\le t\le6$); those finite tests are not the argument for arbitrary rank.

Run `bash replay.sh` from this directory. It compares the two complete outputs and the negative-control results in isolated normal, optimised, and warnings-as-errors Python, all with `-B`. The negative controls corrupt real input files in memory, including removal of an essential cone, a monochromatic edge, a reflected collision and a three-colourable proposed witness. No compiled helper, worker pool, or solver daemon is used; each replay interpreter runs synchronously under `timeout -k 5`. To regenerate a particular certificate, e.g. at order 29, run `timeout -k 5 480 python3 -I -B search.py 29`. Neither a timeout nor an uncovered mask is a proof.

The [final replay](replay-final.log) exited zero. Both readers agreed on each of the 17 order counts, the eligible example and the packing tests in **3/3 modes**. Both rejected **38/38 distinct corruptions**; the source and directory audit found zero core floats, bare assertions, or bytecode artifacts. `INDEPENDENT_ORACLE=PASS` in the receipt refers to these finite results only.

There is no unrestricted proof, no certified nonsplitting graph, and no Lean formalization of a full resolution. Representing an arbitrary graph *inside* a Kneser graph would go in the wrong direction: the two shorter Schrijver copies must be present in the graph being split, not just in a host. The finite search leaves odd circulants of order 45 and above untreated unless a structural argument already supplies a split. It does not enumerate general seven-chromatic graphs even below order 43.
