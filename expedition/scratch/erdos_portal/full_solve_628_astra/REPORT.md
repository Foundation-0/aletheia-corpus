# Erdős problem 628 · Astra follow-up

**Partial, unsolved.** I found no proof of the full Erdős–Lovász Tihany conjecture and no counterexample. The main results here concern the first open balanced pair, several ranges of independence number three, and odd vertex-transitive graphs. The linked proof files are part of this report.

For a finite simple graph let $k=\chi(G)>\omega(G)$, $2\le s\le t$ and $s+t=k+1$. A split means disjoint vertex sets inducing subgraphs of chromatic number at least $s,t$ respectively. Unused vertices may be assigned arbitrarily.

## Results

* **Any $(4,4)$ counterexample has $\alpha\ge5$ and at least 23 vertices.** Every induced subgraph on at most eight vertices would be 3-colourable. If nine vertices require four colours, then $\alpha\ge6$ and the order is at least 27. The [finite lemmas and proof](critical/CRITICAL.md) also give $(4,t)$ for $\alpha\le4$ at $t=4,5,6$, by the reductions below.
* **For $\alpha\le3$ the following ranges admit splits.** This part has a paper proof. It includes the equal pairs $(5,5),(6,6),(7,7)$ and the unequal pair $(4,7)$. There is a uniform result for all $s\ge4$ when $t\ge\max(s,2s-7)$ and $\omega\le s+2$, and a necessary inequality for larger cliques. See [the full argument](alpha/RANGES.md), [the extension lemma](alpha/SIX.md) and [the exceptional six-clique calculation](alpha/FOUR_SEVEN.md).
* **Every odd-order abelian Cayley graph containing a triangle satisfies $(4,4)$** under the problem hypotheses. See [the band proof](odd/ABELIAN.md) and [the elementary small-order supplement](odd/SMALL.md). Together they use no catalogue assumption.
* **No odd-order vertex-transitive counterexample to $(4,4)$ exists through order 47**, using the Holt–Royle catalogue and the earlier prime-order coverage. The new finite check certifies a stronger alternative at the eight searched orders. Each graph is 6-colourable or admits two disjoint 4-chromatic-or-higher sides even after deleting a prescribed vertex.

The table needs only $\alpha\le3$ in addition to the problem hypotheses. Endpoints are inclusive.

| $s$ | $t$ |
|---|---|
| 4 | 4–7 |
| 5 | 5–8 |
| 6 | 6–9 |
| 7 | 7–11 |
| 8 | 9–12 |
| 9 | 11–14 |
| 10 | 13–15 |
| 11 | 15–17 |
| 12 | 17–18 |
| 13 | 19 |
| 14 | 21 |

## Scope relative to prior work

I read the [prior brief](../../BRIEF_full_solve_628_fusion.md), [receipt](../../full_solve_628_receipt.txt) and [report](../full_solve_628/REPORT.md) before starting. I did not rerun the Schrijver/Kneser argument, even-order Cayley result or the earlier labelled circulant search. Some smaller catalogue orders include circulants alongside other graphs. The catalogue test asks for the stronger deletion property.

As of 18 December 2026, the [problem page](https://www.erdosproblems.com/628) and [formal-conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/628.lean) give the same target. The latter still labels the main problem open. I found no full resolution in the follow-up literature check. In particular the [even-hole-free theorem](https://arxiv.org/abs/2607.20376) and the [results of Longbrake and Tariq](https://arxiv.org/abs/2406.15164) have extra hypotheses. An unrestricted theorem for every $s\le3$ would include the unresolved double-critical branch.

[Uyar, Section 3](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf?v=c51048cb) gives the locally bipartite reduction for $(4,4)$, an antihole exclusion and an order bound of 21. [Eriksson's December preprint](https://airr.science/papers/ARR-2026-2A2RYH4SE79NV8FX/) reports $(4,5)$ for $\alpha\le3$ and residual cases for $(4,6)$ and $(5,5)$. These are comparisons with named results. I did not audit those Lean builds or establish priority. The arguments below include the reductions used from recent reports. The general paper proof uses classical graph theory, principally Brooks and Gallai.

## Two reductions

**Clique exchange.** Under nonsplitting, any $s$-clique $L$ leaves a $(t-1)$-colourable graph. Each of those $t-1$ colours must occur on a vertex complete to $L$. Otherwise recolour that entire independent class by giving each vertex the colour of a non-neighbour in $L$, using fresh distinct colours on $L$. This saves a colour on $G$. In particular $L$ has at least $t-1$ common neighbours. This and the following argument are the Stiebitz clique method, also in [Longbrake and Tariq, Lemmas 2.2–2.3](https://arxiv.org/pdf/2406.15164).

Suppose a maximum clique $Q$ has size $w\ge t$, and put $b=k-w$, so $1\le b\le s-1$. Begin with $s$ members of $Q$. Replace one of them by a common neighbour outside $Q$, available since at most $w-s$ common neighbours lie in $Q$. The new vertex misses some $q\in Q$ outside the original $s$-set by maximality. Keep this new vertex and at each subsequent step replace another original member by a new common neighbour outside $Q$. With $j\ge1$ replacements so far, at most $w-s+j-1$ members of $Q$ can be common neighbours, since $q$ remains unavailable. Thus at least $b-j+1$ outside choices exist for $j\le b$. After $b+1$ replacements the resulting $s$-clique leaves $w-(s-b-1)=t$ untouched members of $Q$, a contradiction. Hence $\omega<t$.

**Odd wheel.** In a $K_4$-free nonsplit $(4,t)$ instance, assume $N(v)$ is nonbipartite and take a shortest odd cycle $C$ there. It is induced and has length at least five. Every vertex of $N(v)-C$ sees at most two vertices on $C$. Otherwise successive gaps between its neighbours on $C$ are all at least two by triangle-freeness in $N(v)$. Some gap is odd, and adding the two incident edges gives a shorter odd cycle.

The wheel $C+v$ needs four colours. Colour its complement in the vertex set with $t-1$ colours and take any one class. Colour $C$ with three fresh colours and $v$ with a fourth. The chosen class is independent. Its non-neighbours of $v$ may use the fourth colour and its neighbours of $v$ have a missing cycle colour. This gives at most $4+t-2$ colours in total, impossible. Thus every neighbourhood is bipartite.

For $(4,4)$ the first reduction guarantees the hypothesis of the second. For $\alpha\le4$ and $t=5,6$, if a four-clique existed, $\omega<t$ would leave at most five as the clique number. At $t=5$ even a single common neighbour is impossible. At $t=6$ the required five common neighbours are independent, again impossible. Local bipartiteness now allows [the structural check](critical/CRITICAL.md) to give $\chi\le6$ for $\alpha\le4$ in all three cases.

## What the finite structural proof tests

If $F$ is vertex-minimal needing four colours, every class $S$ of a $(t-1)$-colouring outside it must make $F\cup S$ require five colours. Otherwise we save a colour. Thus **each** proper 4-colouring of $F$ must have an outside vertex in $S$ seeing all four colours. This is a simultaneous constraint, since the same independent set must work for all colourings. The search adjoins vertices of $S$ one at a time, keeping their neighbourhoods in $F$ and testing hereditary obstructions.

Both structural programs exclude all seven locally bipartite critical types at order seven and all seven at order eight. For the 124 types at order nine they exclude every extension by up to five independent vertices. The latter bound is essential. An exploratory uncapped run encountered surviving local patterns and a capacity limit. No unrestricted conclusion about nine-vertex cores follows. Separately, the programs prove that a locally bipartite induced subgraph with $\alpha\le3$ and every seven vertices 3-colourable has at most eleven vertices. They test 112 and 108 pairs of neighbourhood and non-neighbourhood types for the two possible maximum degrees at order twelve.

These finite statements imply that every induced subgraph with $\alpha\le3$ uses at most four colours and one with $\alpha\le4$ at most six. Removing maximum independent sets successively from a hypothetical 7-chromatic counterexample therefore removes at least $5,4,4$ vertices while leaving a graph still needing four colours. The remainder has at least ten vertices unless there was a nine-vertex obstruction, which already forces order at least 27.

## The odd abelian theorem

In a nonsplit graph any set with a disjoint automorphic image is 3-colourable. A triangle translated to $0,u,v$ forces a strong compatibility between the colours on neighbouring translates of that triangle. If $u,v$ generate a proper subgroup, a connected selection of half the nonzero quotient cosets has a 3-colouring whose common colour increments extend over the omitted coset. Inversion handles the other half.

When the triangle generates the group, the proof uses the shortest relation in the triangular lattice. It gives a cyclic sequence of equal-sized levels. On sufficiently long consecutive intervals of levels, the two triangles in each elementary parallelogram force a unique colouring up to permutation. Shorter test sets with disjoint translates enforce the same colouring on edges between the extreme levels. This yields two 3-colourable parts and contradicts $\chi=7$. The [full proof](odd/ABELIAN.md) includes the metric bound on the relation and the endpoint argument. The [small-order addendum](odd/SMALL.md) replaces the catalogue references in its final section. The argument leaves the triangle-free case open in general.

## Counterexample search

I used the [Holt–Royle catalogue](https://doi.org/10.5281/zenodo.4010122) of vertex-transitive graphs, with completeness taken from [Holt and Royle's census](https://arxiv.org/abs/1811.09015). The eight original archives in this directory are by Gordon Royle and Derek Holt, 2020, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The files are unmodified. The [download metadata](data.json) records their original MD5 checksums, which matched. [catalog.py](catalog.py) checks pinned SHA-256 values and concatenates the decompressed graph6 files in increasing valency order. The two readers implement graph6 decoding independently. Their arithmetic and graph-code paths are separate. Both rely on the same frozen source data and extraction order.

| Order | Entries | C rows | W rows |
|---:|---:|---:|---:|
| 21 | 240 | 93 | 147 |
| 25 | 464 | 93 | 371 |
| 27 | 1,434 | 347 | 1,087 |
| 33 | 6,768 | 868 | 5,900 |
| 35 | 11,150 | 988 | 10,162 |
| 39 | 48,462 | 3,343 | 45,119 |
| 45 | 399,420 | 14,267 | 385,153 |
| 47 | 364,724 | 8,771 | 355,953 |
| **Total** | **832,662** | **28,770** | **803,892** |

The $i$th line of each order's `.cert` file applies to the $i$th graph6 record. A C row gives the entire graph a proper colouring with colours 0 through 5. A W row supplies two decimal bit masks of disjoint vertex sets avoiding vertex 0. Each fails exact 3-colourability, so those sets also prove the split in the graph with vertex 0 deleted. Transitivity moves this conclusion to any specified deleted vertex. The two certificate kinds can overlap mathematically. A W row by itself says nothing about whether the full graph is 6-colourable.

Orders below 23 are excluded for the original problem by the structural result, without transitivity. Every odd composite order from 23 through 47 occurs in the table. A transitive permutation group of prime degree $p$ has order divisible by $p$ and hence contains an element of order $p$ by Cauchy's theorem. It acts as a $p$-cycle, making the graph circulant. For the remaining primes below 47 I use the [prior result](../full_solve_628/REPORT.md). That input is used for the original problem only, with no deletion claim at unsearched orders.

### A verified noncirculant meeting the hypotheses

Order 39, record 6,919 (one-based) has $\omega=3$, $\alpha=6$ and $\chi=7$. Six stable sets cover at most 36 vertices. A seven-colouring, indexed from vertex 0, is

```
012212123365432415342003616054156403405
```

The graph6 record is reproduced here so the example can be identified without the archive.

```
fseCKUQbC@okgBdQWQWdO@DO``IKCoQXKIY\QJAI_hHCxAHX?\SDJ_Qao]b@XgEDIgiBpRWMIX_tKg`qBtA`HFOS]QgYdOb_ibK?nOPgKD\W?mAqW\f@GSLjARK?_
```

The edge $01$ has exactly one common neighbour, 14. The pairs $(0,14)$ and $(1,14)$ have five and four common neighbours respectively. Consequently no automorphism interchanges 0 and 1. In every abelian Cayley graph reflection about the sum of two given vertices interchanges them. This example therefore has no abelian Cayley representation, in particular no circulant representation.

The W masks are $317009852160$ and $232745961726$. They describe the sets

```
8 9 10 12 13 14 17 22 24 25 26 27 30 31 32 35 38
1 2 3 4 5 6 7 11 15 16 18 19 20 21 23 28 29 33 34 36 37
```

Both need at least four colours. This eligible graph is eliminated by a positive witness.

## Verification and limits

From this directory run `bash replay.sh` and `bash lean.sh`. No network fetch is needed. The first command includes the independent structural enumeration. The second uses Lean 4.37.1. All compiler and helper executions in the scripts are synchronous under `timeout -k 5`. The checkers use no solver services.

* [Oracle A](oracle_a.cpp) recursively colours one vertex at a time. It exploits symmetry of unused colours. [Oracle B](oracle_b.rs) tries stable sets containing a fixed pivot and asks whether their complements are bipartite. It suffices to try all maximal stable sets containing the pivot since one can enlarge its colour class in a 3-colouring. A uses recursive homogeneous-set search on the example. B computes maximum cliques in the graph and its complement by pivoted Bron–Kerbosch. Both test the exhibited colouring and asymmetric edge.
* The [first structural reader](critical/oracle_a.cpp) generates graphs by canonical augmentation. The [second](critical/oracle_b.cpp) uses degree-ordered matrices and a dictionary of labelled obstructions. They have no shared project code or common precomputed list of critical types. [Proof and coverage details](critical/CRITICAL.md) explain the pruning rules.
* [search.cpp](search.cpp) is an untrusted certificate generator and [example.cpp](example.cpp) locates the illustrative graph. A search budget can affect which row is attempted. Both replays make exact decisions without internal node cutoffs. After materializing the graph6 files, one can regenerate e.g. order 39 by compiling `timeout -k 5 60 g++ -std=c++20 -O3 search.cpp -o produce` and running `timeout -k 5 150 ./produce <39.g6 >39.new`.
* The [controls](controls.py) include malformed graph6, out-of-range and intersecting sets, a forbidden vertex, colour conflicts, proper subsets that are 3-colourable, malformed decimal fields, and bad example data. The two catalogue readers independently reject 46/46 distinct corrupted rows and accept three positive baselines. The input-free structural programs have no certificate parser. The [replay log](replay.log) records parity in three builds. The [source audit](audit.py) checks arithmetic source conventions and bytecode hygiene.
* [Transfer.lean](Transfer.lean) proves the rainbow necessity, the independence-number and order deductions from explicitly stated finite hypotheses, and the numerical table check against inequality (1). Its order-23 deduction assumes the nine-vertex condition, which the separate finite check implies at the small orders in question. The [fresh replay](lean.log) returned zero with no proof holes. The enumeration, catalogue completeness, abelian argument and general graph-theoretic proof of the parameter ranges have not been formalized in Lean.

No unrestricted proof, exhaustive general-graph search or nonsplitting witness was obtained. In particular the conditions on a $(4,4)$ counterexample provide no upper bound on its order. The independence-three argument leaves other pairs, including $(8,8)$, unresolved here. The catalogue excludes a specific symmetry class through a finite order. No timeout, heuristic failure or extrapolation from that class is used as a nonexistence proof.
