# Erdos #151: partial result, not a resolution

Every simple undirected circulant on at most 68 vertices satisfies the proposed
inequality. There is a triangle-containing graph on 41 vertices attaining it:
the minimum transversal has size 31, exactly `41 - H(41)`. Neither result
settles the question for arbitrary graphs.

## Statement and evidence

The ranked JSON entry, the ranked Markdown entry, key `151` of
`full_solve_live_evidence/extracted.json`, and the text of the live
[problem](https://www.erdosproblems.com/151) in `live151.html` agree (including
the inequality, after converting HTML line breaks). The three clauses are:

1. Hit every **inclusion-maximal clique of the whole graph** of order at least
   two. Lone edges count, isolated vertices do not, and triangles inside a
   larger clique are not separate requirements.
2. `H(n)` is the **minimum** independence number among triangle-free graphs on
   `n` vertices. Equivalently `H(n) = max{k : R(3,k) <= n}` for `n >= 1`.
3. The question is whether `tau(G) <= n - H(n)` for every graph. Write
   `beta(G) = n - tau(G)`; it is the maximum size of a set containing no
   required clique. Disproof needs `beta(G) < k` and `R(3,k) <= n`.
   Merely having small independence number does not suffice. For example,
   `beta(K_n) = n-1` for `n >= 2`, not the largest triangle-free induced order.

The supplied forum evidence includes post 388 (original reference, Erdos,
Gallai and Tuza, 1992, Problem 1), post 9162 (SAT through 22, only 27 of 108
cases at 23, tight triangle-containing examples at 6,7,9,10,11 but not 5,8),
and post 9214 / partial claim 369 (a minimum-counterexample and triangle-edge
incidence proof through 39). The claim reduces the link parameter to at most
two there; it is not a bound of two at all orders. The source snapshot shows
no exposition and no currently-working marker. Separately, a later
[unrefereed preprint](https://doi.org/10.5281/zenodo.24753679) claims the
inequality below `R(3,13)`, including through 59, building on the
[through-46 preprint](https://doi.org/10.5281/zenodo.24752512). Neither
finite claim is an input to the results here.

For `k = 1,...,9`, the exact Ramsey values are `1,3,6,9,14,18,23,28,36`.
[Angeltveit (2025)](https://doi.org/10.37236/12936) proves `R(3,10) <= 41`;
the known lower bound is 40. Thus `H(40)` could be 9 or 10, but **`H(41)=10`**
since `R(3,11) >= 47`. [Small Ramsey Numbers, revision 18, Table Ia](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf)
gives the bounds `40..41, 47..50, 53..59, 61..68, 67..77, 74..87` for
`k=10,...,15`. The search only uses the more conservative lower bound 60 at
`k=13`. Lower bounds on the Ramsey numbers give an **upper** target on `H`
when excluding counterexamples, not a threshold at which to declare one.

## Exhaustive cyclic search

Identify the vertices with `Z/n`. The input is *any* subset of the distances
`1,...,floor(n/2)`, including the even-order involution with degree cost one.
The result is exhaustive for these distance sets, not for arbitrary graphs
or all Cayley groups. The trivial empty order satisfies the bound as well.

Use the upper target `h = #{k : L_k <= n}`, where `L_k` are the lower bounds
`1,3,6,9,14,18,23,28,36,40,47,53,60,67,74`. Thus `H(n) <= h` on the search
range. Three disjoint cases suffice:

- Degree at least `h`: any open neighbourhood is good because its vertex
  extends every clique in it.
- A remaining triangle-free graph: the required cliques are its edges, so
  `beta = alpha >= H(n)` by definition, even if `H(n) < h`.
- Otherwise: exhibit a set of size at least `h` and verify that none of its
  cliques of order at least two is globally maximal.

The 68 orders contain **51,539,607,549 distance sets**. The degree inequality
handles 51,526,768,989 without graph enumeration. The other 12,838,560 are
covered by 849,253 representatives under multiplication by units modulo `n`;
these are multiplier orbits, not claimed to be distinct isomorphism types.
96,778 representatives were certified triangle-free; the other **752,475**
have explicit good sets. There are no unresolved rows.

`circulant.cpp` generates the data. It enumerates maximal cliques through
zero via their links; translation tests whether a new vertex completes one
of them. It tries greedy constructions first, then exact branching if needed.
The proof of exclusion relies on the *certificates*, not on greedy success
rates or the absence of a failed search.

`check_circulant.cpp` independently reads the saved rows. For a `W` row it
enumerates cliques **inside the proposed set** and intersects their open
neighbourhoods in the **whole graph**. An empty intersection for any clique
of size at least two rejects the certificate. `T` rows receive a direct
triangle test. The checker expands multiplier orbits, rejects repetition,
and compares their union size with the sparse count
`sum binom(floor((n-1)/2),j)` over `2j+e<h`, with `e=0` for odd `n` and
`e=0,1` for even `n`. It agreed with the search on every order.

`circulant-summary.tsv` and `checked-summary.tsv` have columns `n, h,
all_distance_sets, sparse_sets, representatives, T, W, unresolved`. In
`circulant-witnesses.tsv.gz` each row is `n, distance_mask, T/W, high64, low64`.
Bit `d-1` denotes distance `d`; bit `v` of the combined witness denotes vertex `v`.

## Tight asymmetric graph

Take vertices `0,...,40` of [Exoo's 46-vertex construction](https://cs.indstate.edu/ge/RAMSEY/g.3.11.46)
in the downloaded row order (`exoo46.txt`). Insert the single edge `{17,34}`.
The resulting graph has 176 edges; its nontrivial maximal cliques are **173
lone edges and one triangle**. Its exact `beta` is 10, not 9. For example
`{0,3,4,6,10,14,16,18,27,36}` is good. The full edge list and an independently
computed optimum are in `tight-41.json`.

`plant.py` completes a clique on a specified 2- or 3-set `S` of the base.
All edges between outsiders remain maximal: a mixed triangle on two outsiders
would already be a base triangle. For each outsider `x` with nonempty root
neighbourhood `B_x`, the unique maximal clique containing `x` and any root is
`{x} union B_x`. The roots themselves form a maximal clique exactly when no
outsider sees them all. Fix the chosen roots `P subset S`; reject a forbidden
full root clique, exclude outsiders with `empty != B_x subset P`, and compute
the exact independence number on the remaining outsiders. Maximizing over
`P` gives `beta`. The independence recursion branches on which vertex of a
closed neighbourhood belongs to a maximum independent set.

| Plant (counted by labelled root set) | beta=10 | beta=11 | beta=12 |
| --- | ---: | ---: | ---: |
| Single new edge forming a triangle (all 610 choices) | 2 | 608 | 0 |
| Complete a triple (all 10,660 choices) | 3 | 2,859 | 7,798 |

These are counts of operations, not an isomorphism census. The independent
solver `tight_oracle.py` does not use the planting formula. It enumerates
the globally maximal cliques, lists maximal independent sets of the graph
of required **pairs**, and for each still-contained larger required clique
branches on one vertex to omit. Every good set is contained in some starting
pair-independent set, and every branch rule is exhaustive. Recomputing from
scratch after deleting each of the 41 vertices gives `tau=30` in **41/41**
controls. This corroborates an equality example, not a disproof.

## An all-orders obstruction to clique planting

**Lemma.** Suppose the vertices admit a partition into cliques such that no
triangle meets three different parts. Then there is a triangle-free spanning
subgraph containing an edge of every nontrivial maximal clique of `G`.
Consequently `beta(G) >= H(n)`.

**Construction.** In every nonsingleton part `i` pick distinct `a_i,b_i` and
keep just the one internal edge `a_i b_i`. Start by keeping all cross edges.
Suppress `b_i x` whenever `x` lies outside part `i` and is adjacent to `a_i`
in `G`; apply this test at both ends of every cross edge. The kept graph has
no triangle. A triangle cannot be internal or meet three parts; a triangle
using `a_i b_i` loses its cross edge at `b_i`.

**Coverage.** An internal maximal clique must be the entire part, hence has
a kept edge. A mixed maximal clique meets exactly two parts, say in nonempty
sets `A,B`. Suppose it contains neither distinguished pair. If each side has
a vertex other than its designated `b`, join those two vertices: their edge
is kept (a singleton part has no designated `b`). The remaining case, up to
symmetry, is `A={b_i}`. Since `a_i` is not in the clique, maximality gives a
vertex `y` in `B` not adjacent to `a_i`. The edge `b_i y` is not suppressed
at the `i` end. If it were suppressed at the other end then `y=b_j` and
`b_i` would be adjacent to `a_j`. Now `a_j` is adjacent to the whole clique
apart from itself, so maximality forces `a_j` into `B`, contrary to the
assumption that `B` contains no distinguished pair. Thus some edge is kept
in every case. An independent set of the kept spanning graph is good in `G`,
proving the lemma.

In particular **completing any collection of pairwise disjoint vertex sets
to cliques in a triangle-free Ramsey graph can never disprove #151**.
Use those sets and the remaining singletons as parts: a triangle meeting
three parts would have consisted entirely of old edges. No assumption on
the number or size of the plants, the order, or the Ramsey gap is needed.
This explains why some natural perturbations attain equality but cannot
cross it. It makes no assertion that a suitable partition always exists.

## Arbitrary extensions of punctured Ramsey seeds

Here the new vertices and **all edges involving them are unrestricted**;
only an induced core `B` is prescribed. Suppose `beta(G) <= b`. Then
`Delta(G) <= b` by the neighbourhood argument. Let `I` be an independent
`b`-set of `B`. Every outside vertex `v` must have a **globally maximal edge**
to some member of `I`: otherwise `I+v` would be good, since it contains no
clique larger than a pair. Therefore

```
|V(G) - V(B)| <= sum_{u in I} (b - degree_B(u)).
```

Use the matrices `3-k-m-1.adj` from
`https://www.ramseygraphs.org/graph/3-k-m-1/adjacency.txt` (substitute the
numeric IDs below). Independently of any Ramsey label attached by the
repository, the explicit witnesses can be checked against these graphs.
For each seed of order `m`, delete **every** choice of `d=0,1,2` vertices.
`slack.cpp` enumerates independent `b`-sets, minimizing this degree budget
for each puncture. Each `.slack.tsv` row is `m,b,deleted1,deleted2,budget,
high64,low64` (`-1` denotes no deletion). `check_slack.py` directly checks
all 9,056 deletion choices and witnesses; the conclusions need only their
budgets, not proof of optimality.

The entries below are sufficient total orders: every graph of at least that
order containing **any** of the indicated punctured seeds as an induced
subgraph has `beta >= b+1`, whatever the rest of the graph looks like.

| Seed | b | d=0 | d=1 | d=2 |
| --- | ---: | ---: | ---: | ---: |
| 3-10-39-1 | 9 | 41 | 42 | 44 |
| 3-11-46-1 | 10 | 47 | 47 | 48 |
| 3-12-52-1 | 11 | 53 | 53 | 54 |
| 3-13-59-1 | 12 | 60 | 60 | 61 |
| 3-13-60-1 | 12 | 61 | 62 | 64 |
| 3-14-66-1 | 13 | 67 | 68 | 69 |

This is a lower bound on `beta`, not the assertion `H(n)=b+1` at every
listed order or for arbitrarily large `n`.

### Sharper result for the twice-punctured 39-vertex seed

Suppose `b=9` and write `L_v` for the vertices of the core joined to an
outsider `v` by a **globally maximal edge**. This profile is independent in
the core (a pair joined there would make a triangle through `v`), has size
at most 9, and must hit *every* independent core 9-set. It can use `u` only
if `9-degree_B(u)>0`. Across all outsiders, `u` has that many available
slots. Thus the profiles pack subject to these capacities; they may repeat,
and each can be shrunk to an inclusion-minimal admissible profile for this
necessary test. A feasible packing need not give a feasible graph.

`profiles.py` searches these packings after every deletion of up to two seed
vertices. `check_profiles.py` builds the minimal profiles independently by
processing one hitting constraint at a time; it checks a displayed packing
of size `t` and rules out every multiset of `t+1` minimal profiles. There
are 4,511 independent 9-sets before puncturing. The maxima are:

| Deleted | Number of punctures with each maximum packing size |
| ---: | --- |
| 0 | `0: 1` |
| 1 | `1: 39` |
| 2 | `2: 739`, `3: 2` |

In particular **any** graph on at least 41 vertices that contains one of the
37-vertex twice-punctured cores as an induced subgraph has `beta >= 10`,
improving the elementary budget threshold 44. Even at order **40**, all the
extensions satisfy #151 without deciding `H(40)`:

- All but two punctures cannot accommodate the three outsiders if `beta<=9`.
- For deletions `{22,35}` and `{35,36}`, the respective families of minimal
  profiles have one and four members (`checked-profiles.json`). Neither
  family contains three pairwise disjoint members. A triangle of outsiders
  would require three pairwise disjoint profiles: two adjacent outsiders
  cannot share a globally maximal edge-neighbour. Consequently the three
  outsiders induce a triangle-free graph.
- When **both parts induce triangle-free graphs**, keep the edges within the
  parts and all globally lone edges. No triangle survives, since a lone edge
  is in no triangle. Every maximal clique of size at least three contains an
  internal edge by pigeonhole, and every maximal edge was kept. The resulting
  spanning subgraph gives `beta >= H(40)`. If instead `beta>=10`, the same
  conclusion already follows from `H(40)<=10`.

This last argument closes the two exceptional *extensions*, not the value
of the Ramsey number. None of these computations assumes every possible
counterexample contains a punctured seed.

## What is not proved

Heredity narrows the full problem but does not reduce it to circulants. A
good set in `G-v` is good in `G` because any maximal clique of `G` contained
in that set would still be maximal in `G-v`. Hence the least order of a
counterexample must be a jump `n = R(3,H(n))`. At such a jump a bad graph
must have both `Delta(G)` and `alpha(G)` strictly below `H(n)`. These are
necessary conditions, not a way of constructing a counterexample.

There is no argument here that a least counterexample has cyclic symmetry,
a triangle-free-spanning certificate, or one of the prescribed induced cores.
The orbit count does not exclude even a single order of *all graphs* beyond
the existing literature; no unbounded-order argument or violating graph was
found. No Lean or full-resolution parity certification is claimed.
