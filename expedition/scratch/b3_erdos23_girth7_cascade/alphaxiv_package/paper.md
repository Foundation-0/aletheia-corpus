# Making graphs of odd girth 7 and 9 bipartite: sharp bounds from closed-walk flag algebras

Ahraz Arifuddin

## Abstract

How many edges must be deleted from an $`N`$-vertex graph with no short odd cycles to make it bipartite? A conjecture attributed to Erdős (Füredi and Simonovits, Conjecture 14.12) says $`N^2/(2k+1)^2`$ deletions always suffice when the shortest odd cycle has length at least $`2k+1`$.

We prove the cases $`k=3`$ and $`k=4`$: odd girth at least $`7`$ gives $`N^2/49`$, and odd girth at least $`9`$ gives $`N^2/81`$.

Both bounds are sharp on balanced blow-ups of $`C_7`$ and $`C_9`$, and those blow-ups are the only equality cases. Near equality, the mean square deviation of the relative degrees from $`2/n`$ is at most $`650\,\varepsilon`$ for $`n=7`$ and $`2942\,\varepsilon`$ for $`n=9`$, where $`\varepsilon`$ is the relative gap to the bound.

The proof is a flag algebra argument (a sum of squares certificate over counts of small coloured subgraphs). Its new ingredient colours each pair of vertices by the length of a shortest connecting walk, so that long odd cycles become three-point rules.

The $`k=3`$ bound is kernel-checked in Lean 4. The $`k=4`$ bound rests on an exact rational certificate with a public verifier. Near-extremal graphs are close to the blow-up in edit distance: $`\mathrm{ed}(G)=O_n(\varepsilon^{1/3}N^2)`$, with the linear rate $`O(\varepsilon N^2)`$ open. We also show that triangle-free graphs with few five-cycles satisfy the $`N^2/25`$ bound.

Erdős Problem 23 ($`k=2`$) and every case $`k\ge5`$ remain open.

# Introduction

Let $`G`$ be a finite simple graph with $`N`$ vertices. Write $`D_2(G)`$ for the least number of edges whose deletion makes $`G`$ bipartite. Equivalently, $`D_2(G)`$ is the least number of monochromatic edges over all red and blue colourings of the vertices.

The odd girth of $`G`$ is the length of its shortest odd cycle. A bipartite graph has no odd cycle, and we give it infinite odd girth.

Erdős asked how large $`D_2(G)`$ can be when $`G`$ has no short odd cycles. For a triangle-free graph on $`5n`$ vertices he conjectured $`D_2(G)\le n^2`$. This is Erdős Problem 23 (Bloom 2026), and it is open. The balanced blow-up of the five-cycle attains it.

The general form appears in the survey of Füredi and Simonovits (Füredi and Simonovits 2013) as Conjecture 14.12, attributed there to Erdős (Erdős 1986). If $`G`$ has $`(2k+1)n`$ vertices and odd girth at least $`2k+1`$, then $`D_2(G)\le n^2`$. The case $`k=2`$ is Problem 23. The blow-up of $`C_{2k+1}`$ with parts of size $`n`$ attains the bound for every $`k`$.

## Results

We settle the cases $`k=3`$ and $`k=4`$. Write $`n=2k+1`$. Everything below is stated for all $`N`$, not only for multiples of $`n`$. Section 2 shows that the two formulations are equivalent.

<div id="thm:k3" class="theorem">

**Theorem 1**. *Every finite graph $`G`$ on $`N`$ vertices with odd girth at least $`7`$ satisfies $`D_2(G)\le N^2/49`$. The bound is attained by the balanced blow-up of $`C_7`$ on $`N=7m`$ vertices.*

</div>

<div id="thm:k4" class="theorem">

**Theorem 2**. *Every finite graph $`G`$ on $`N`$ vertices with odd girth at least $`9`$ satisfies $`D_2(G)\le N^2/81`$. The bound is attained by the balanced blow-up of $`C_9`$ on $`N=9m`$ vertices.*

</div>

The next theorem measures how far a near-extremal graph can be from regular. Write $`d(v)`$ for the degree of $`v`$. The bound is on the mean square deviation from the target $`2/n`$, which is the relative degree in the extremal blow-up.

<div id="thm:stab" class="theorem">

**Theorem 3**. *Let $`n\in\{7,9\}`$. Let $`G`$ have $`N\ge1`$ vertices and odd girth at least $`n`$, and put $`\varepsilon=1-n^2D_2(G)/N^2`$. Then $`0\le\varepsilon\le1`$ and
``` math
\frac1N\sum_{v}\Bigl(\frac{d(v)}{N}-\frac2n\Bigr)^2\le C_n\,\varepsilon,
\qquad C_7=650,\quad C_9=2942.
```
Equivalently, the left side is at most $`n^2C_n\bigl(1/n^2-D_2(G)/N^2\bigr)`$.*

</div>

<div id="cor:eq" class="corollary">

**Corollary 1**. *Let $`n\in\{7,9\}`$ and let $`G`$ have $`N\ge1`$ vertices and odd girth at least $`n`$. Then $`D_2(G)=N^2/n^2`$ if and only if $`n`$ divides $`N`$ and $`G`$ is a balanced blow-up of $`C_n`$.*

</div>

The last theorem concerns the open case $`k=2`$. Call a graph triangle-free if it has no $`3`$-cycle. Let $`\#C_5`$ be its number of $`5`$-cycles.

<div id="thm:b" class="theorem">

**Theorem 4**. *Let $`G`$ be a triangle-free graph on $`N`$ vertices. If $`\#C_5\le N^5/60000`$, or more generally if $`\#C_5\le N^5/50500`$, then $`D_2(G)\le N^2/25`$. Moreover every triangle-free graph satisfies
``` math
\frac{D_2(G)}{N^2}\le\frac1{49}+\frac25\,S,
```
where $`S`$ is the probability that $`xy`$ is an edge and $`z`$ has a common neighbour with $`x`$ and with $`y`$, for independent uniform vertices $`x,y,z`$.*

</div>

Here $`S\le 12/245`$ gives $`N^2/25`$. The quantity $`S`$ is not $`\#C_5/N^5`$. Section 7 states the exact normalisation.

## Verification status

The results have different levels of checking. The table keeps them apart. PR 309 and PR 310 are pull requests of the Foundation-0 math0 repository (Table 7).

| Result | Verification level | Public location |
|:---|:---|:---|
| Theorem 1 and sharpness at $`n=7`$ | Lean 4 kernel-checked | PR 309 |
| Theorem 1, rational certificate | Exact rational certificate | PR 310 |
| Theorem 2 | Exact rational certificate, 59,417 patterns. Lean port pending | PR 310 |
| Theorem 3 | Exact rational linear solves, then a written deduction | PR 310 |
| Corollary 1 | Written proof from certified bounds | This paper |
| Corollary 2 | Written proof from certified bounds | This paper |
| Theorem 4 at $`N^5/60000`$ | Lean 4 kernel-checked | PR 309 |
| Theorem 4 at $`N^5/50500`$ and slope $`2/5`$ | Exact rational certificate | PR 310 |
| Order-6 obstruction at $`k=2`$ | Exact computation (not kernel-checked), implemented row family only (Section 8) | PR 309 |
| Screening of 19 graphs | Exact computation (not kernel-checked), exact maximum cuts | PR 310 |
| $`k=2`$, $`k\ge5`$, linear-rate edit-distance stability | None | Open |

Table 1. What was checked, and how.

The Lean development is pull request 309 of the Foundation-0 math0 repository, commit `1b0c483` (Foundation-0 2026a). It contains the kernel-checked $`k=3`$ theorem, the sharpness theorem, the $`N^5/60000`$ pentagon theorem and the verifier `verify_erdos23.py`.

The exact certificate payloads for $`k=3`$, $`k=4`$, the $`N^5/50500`$ threshold, the slope $`2/5`$, the stability solves and the screening are in pull request 310, commit `92341fd1` (Foundation-0 2026b), in the script `probe_erdos23_neighbors.py`.

The file `ERDOS23_NEIGHBORS_CERT.json` is only the certificate summary and digest manifest.

The self-contained verifier of pull request 310 embeds the four rational certificate inputs ($`R`$, $`P`$, the cut rules and multipliers, and the explicit pentagon multiplier $`\nu=3672335/1`$).

From these inputs it computes the stability vectors $`w`$ and $`P^{-1}w`$ (by `solve_exact`) and the eight normalized trade-off weights $`L_t/a_t`$ with their minimum $`\ell_0=3{,}400{,}719`$ (by `tradeoff`) in exact rational arithmetic.

Pull request 309 separately carries its own Lean proof files; they are not the source of those four payloads.

The Lean development uses only the core library, with no Mathlib, no `sorry` and no `native_decide`. The printed axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`. It was built with Lean 4.36.0 and 4.37.1, and `leanchecker --fresh` returned success.

## What remains open

Erdős Problem 23 is the case $`k=2`$ (triangle-free graphs, $`N^2/25`$). Nothing here settles it. Theorem 4 proves it only for triangle-free graphs with few $`5`$-cycles.

The cases $`k\ge5`$ (the first is $`N^2/121`$ for odd girth at least $`11`$) are open. Polynomial edit-distance stability $`\mathrm{ed}(G)=O_n(\varepsilon^{1/3}N^2)`$ holds (Corollary 2). Only the linear rate $`O(\varepsilon N^2)`$ and the optimal exponent remain open. Section 9 lists falsifiable questions.

## Prior work

Erdős, Faudree, Pach and Spencer (Erdős et al. 1988) proved $`D_2(G)\le N^2/18`$ for triangle-free graphs. Balogh, Clemen and Lidický (Balogh et al. 2021) improved this to $`N^2/23.5`$ and confirmed $`N^2/25`$ outside an intermediate density range. Their problem collection (Balogh et al. 2022) restates the question.

Erdős, Győri and Simonovits (Erdős et al. 1992) treat triangle-free graphs, and more generally graphs avoiding a fixed $`3`$-chromatic graph, with at least about $`N^2/5`$ edges. They identify pentagon-like graphs as extremal in that dense range. Their Theorem 7 is a canonical edge-deletion statement for blow-ups.

The paper (Erdős et al. 1992) does not establish the sharp conjectured bounds at odd girth $`7`$ or $`9`$. The Erdős problem registry page (Bloom 2026) lists no proof claims.

Fox, Himwich and Mani (Fox et al. 2021) bound the edges needed to make an $`H`$-free graph $`k`$-colourable, with unspecified constants. That is a different parameter.

Andrásfai, Erdős and Sós (Andrásfai et al. 1974) show that odd girth at least $`2k+1`$ and minimum degree above $`2N/(2k+1)`$ force a bipartite graph. Their threshold $`2N/n`$ is the degree of the extremal blow-up, and Corollary 1 recovers that degree from equality alone.

A 2026 preprint (Ferudun 2026) on $`5n`$-vertex triangle-free graphs withdrew in its second version the claim of a proof for small $`n`$. We do not use it. We know of no prior proof or stability statement for odd girth $`7`$ or $`9`$ in the survey, the registry and the papers cited here, so priority is provisional.

# Preliminaries

All graphs are finite and simple. A walk may repeat vertices and edges. A closed walk of odd length contains an odd cycle of at most that length. Split it at a repeated vertex, and keep an odd closed part.

## Cuts and the empty graph

A cut is a map $`V(G)\to\{0,1\}`$. An edge is monochromatic if its ends get the same value. Then $`D_2(G)`$ is the minimum, over cuts, of the number of monochromatic edges. For a random cut, the expected number of monochromatic edges is at least $`D_2(G)`$.

For $`N=0`$ every bound in this paper reads $`0\le0`$. Sampling a uniform vertex, dividing by $`N^2`$ and averaging degrees are undefined. All normalised statements therefore assume $`N\ge1`$.

## All $`N`$ versus multiples of $`n`$

The survey states the conjecture for $`N=nm`$ and the bound $`m^2`$. Our statements are for all $`N`$. They are equivalent.

<div id="lem:twin" class="lemma">

**Lemma 1**. *Let $`G`$ have $`N`$ vertices and odd girth at least $`n`$. Replace each vertex by $`n`$ independent twins and each edge by a complete join between the twin classes, giving $`G[n]`$. Then $`G[n]`$ has odd girth at least $`n`$ and $`D_2(G[n])=n^2D_2(G)`$.*

</div>

<div class="proof">

*Proof.* A cycle of $`G[n]`$ projects to a closed walk of the same length in $`G`$. This gives the odd girth. A cut of $`G`$ lifts to a cut of $`G[n]`$ with $`n^2`$ times as many monochromatic edges, so $`D_2(G[n])\le n^2D_2(G)`$.

Conversely, take any cut of $`G[n]`$ and choose one twin per class uniformly at random. The induced cut of $`G`$ has expected monochromatic count equal to $`1/n^2`$ times that of the large cut. So the large cut has at least $`n^2D_2(G)`$ monochromatic edges. ◻

</div>

The graph $`G[n]`$ has $`nN`$ vertices, a multiple of $`n`$. The divisible case with parameter $`N`$ gives $`n^2D_2(G)\le N^2`$. So the divisible statement implies ours, and the converse is immediate.

# Sharpness

Let $`n=2k+1\ge5`$. The balanced blow-up $`C_n[m]`$ has parts $`V_0,\dots,V_{n-1}`$, each with $`m`$ vertices labelled by $`\mathbb Z_m`$. Two vertices are adjacent when they lie in cyclically consecutive parts. It has $`N=nm`$ vertices. Every cycle of it maps to $`C_n`$ by a homomorphism, so its odd girth is $`n`$.

<div id="prop:sharp" class="proposition">

**Proposition 1**. *$`D_2(C_n[m])=m^2=N^2/n^2`$.*

</div>

<div class="proof">

*Proof.* For $`(a,b)\in\mathbb Z_m^2`$ let $`Z_{a,b}`$ be the $`n`$-cycle that uses, in $`V_0,V_1,\dots,V_{n-1}`$ in order, the vertices with labels
``` math
a,\,b,\,a,\,b,\,\dots,\,a,\,b,\,a+b.
```
The edge of $`Z_{a,b}`$ between two consecutive parts has a label pair, and each of the $`n`$ label pairs determines both $`a`$ and $`b`$. Hence two different cycles share no edge.

We have $`m^2`$ edge-disjoint odd cycles, and every cut leaves a monochromatic edge on each, so $`D_2\ge m^2`$.

Deleting all $`m^2`$ edges between $`V_0`$ and $`V_1`$ leaves a graph whose parts form a path, which is bipartite. No division in $`\mathbb Z_m`$ is used, so composite $`m`$ is allowed. ◻

</div>

# The method

Flag algebras prove inequalities between densities of small subgraphs. One writes a combination of densities as a sum of squares plus terms known to be nonnegative.

Fix $`k\in\{3,4\}`$, $`n=2k+1`$, a graph $`G`$ with odd girth at least $`n`$ and $`N\ge1`$ vertices, and put $`F=D_2(G)/N^2`$. We prove $`F\le1/n^2`$ by contradiction. Suppose $`n^2F>1`$.

## Colours from closed walks

For vertices $`x,y`$, possibly equal, let $`c(x,y)`$ be the length of a shortest walk of positive length from $`x`$ to $`y`$ if that length is at most $`k-1`$, and $`0`$ otherwise. The colours are $`\{0,1,2\}`$ for $`k=3`$ and $`\{0,1,2,3\}`$ for $`k=4`$.

Then $`c(x,y)=1`$ exactly when $`xy`$ is an edge. A non-isolated vertex has $`c(x,x)=2`$ (go to a neighbour and back), and an isolated vertex has $`c(x,x)=0`$. Vertices in different components get colour $`0`$. Walks concatenate even when sampled vertices coincide, so no distinctness is needed.

## Three-point rules

Take three sampled positions with pair colours $`(a,b,c)`$. The triple is forbidden when it contradicts the meaning of the colours or creates a closed odd walk of length at most $`2k-1`$. The latter cannot occur at odd girth $`n`$.

| Triple | Used at | Reason |
|:---|:---|:---|
| $`(0,1,1)`$ | $`k=3,4`$ | a walk of length 2 contradicts colour 0 |
| $`(0,1,2)`$ | $`k=4`$ | a walk of length 3 contradicts colour 0 |
| $`(1,1,1)`$ | $`k=3,4`$ | closed odd walk of length 3 |
| $`(1,1,3)`$ | $`k=4`$ | both ends of the colour 3 pair are adjacent to one vertex, so that colour is at most 2 |
| $`(1,2,2)`$ | $`k=3,4`$ | closed odd walk of length 5 |
| $`(1,3,3)`$ | $`k=4`$ | closed odd walk of length 7 |
| $`(2,2,3)`$ | $`k=4`$ | closed odd walk of length 7 |

Table 2. Forbidden colour triples. For $`k=3`$ only the first, third and fifth rows apply.

A pattern is a colouring of the $`10`$ pairs among five positions in which no three positions form a forbidden triple. For $`k=3`$ there are $`7{,}159`$ labelled patterns and $`127`$ orbits under relabelling the five positions. For $`k=4`$ there are $`59{,}417`$ labelled patterns and $`777`$ orbits.

An independent count, which assigned the ten pairs one at a time and tested each completed triangle, reproduced $`7{,}159`$, $`127`$, $`59{,}417`$ and $`777`$. It is enough to prove our inequality on this finite set of patterns, even though some patterns may not occur in any graph.

## Cut rules

Sample five vertices $`r_0,r_1,r_2,x,y`$ independently and uniformly, with replacement. Call $`r_0,r_1,r_2`$ the roots. Their three pair colours form the root type $`t`$.

A cut rule $`j`$ is attached to one root type $`t_j`$. Given the roots, it assigns to each vertex $`v`$ a number $`s_j(v)\in\{0,1,2\}`$ that depends only on the colours from $`v`$ to the roots. Vertex $`v`$ then joins side one with probability $`s_j(v)/2`$, independently for each vertex of $`G`$.

An edge $`uv`$ is monochromatic with probability $`\tfrac14\bigl(s_us_v+(2-s_u)(2-s_v)\bigr)`$. Put $`A_j(x,y)=s_xs_y+(2-s_x)(2-s_y)`$. Every realised cut has at least $`D_2(G)`$ monochromatic edges.

Ordered sampling counts each edge twice, so
``` math
\mathbb E\bigl[\mathbf 1_{xy\in E}A_j(x,y)\mid r_0,r_1,r_2\bigr]=\frac{8}{N^2}\,\mathbb E[\#\text{monochromatic edges}\mid r_0,r_1,r_2]\ge 8F
```
whenever the root type is $`t_j`$. Hence the row $`\mathbf 1_{t_j}\bigl(n^2\mathbf 1_{xy\in E}A_j(x,y)-8\bigr)`$ has expectation at least $`8\Pr(t_j)(n^2F-1)`$.

This stays valid when a free vertex equals a root. If $`x=y`$ the edge indicator is zero.

## Normalising the cut multipliers

The certificate gives each rule a positive integer multiplier $`\lambda_j`$. Their sum $`L=\sum_j\lambda_j`$ is $`5{,}597{,}318{,}920`$ for $`k=3`$ and $`51{,}413{,}414{,}640`$ for $`k=4`$. It is not $`1`$.

Dividing by $`L`$ normalises the coefficients. The weights of the mixture of cuts that a graph actually sees are different, because each rule fires only on its root type. Put
``` math
Z(G)=\sum_j\lambda_j\Pr(t_j),\qquad w_j(G)=\frac{\lambda_j\Pr(t_j)}{Z(G)}.
```
When $`Z(G)>0`$ these weights sum to $`1`$.

Sampling the roots conditionally on type $`t_j`$ then gives a genuine weighted average of random cuts, each with expected cost at least $`F`$. Note $`Z(G)\le L`$.

## Squares

Each positive semidefinite block is a matrix $`H=RPR^{\mathsf T}`$, where $`P`$ is an integer matrix whose leading principal minors are all positive. Fraction-free elimination checks this exactly. These matrices and all multipliers are embedded in the verifier script, not in the JSON manifest. The rows of $`R`$ are indexed by flags, which record the colours of a point (or a pair of points) relative to the roots.

Given three roots $`R_0=(r_0,r_1,r_2)`$ of a fixed type, the free points $`x`$ and $`y`$ are independent and identically distributed. If $`d`$ is the probability vector of the flag of $`x`$, then $`\mathbb E[H(f(x),f(y))\mid R_0]=d^{\mathsf T}Hd\ge0`$. One block conditions on a single root.

Given $`r_0`$, the pairs $`(r_1,r_2)`$ and $`(x,y)`$ are independent and identically distributed, and the same argument applies.

For $`k=3`$ there are $`8`$ blocks with ranks $`20`$, $`12`$, $`17`$, $`11`$, $`14`$, $`7`$, $`11`$, and $`12`$. For $`k=4`$ there are $`14`$ blocks, thirteen with three roots and one with a single root. Their ranks are $`39`$, $`21`$, $`30`$, $`36`$, $`20`$, $`23`$, $`26`$, $`34`$, $`11`$, $`17`$, $`18`$, $`27`$, $`28`$, and $`25`$.

Several resulting forms are singular, although every $`P`$ is positive definite.

## Summing over the 120 orderings

Let $`\phi(g)`$ be the total score of a labelled pattern $`g`$: the cut rows plus the squares. A single ordering does not have a fixed sign. For $`k=4`$ the largest individual score is $`2{,}110{,}568{,}113{,}784>0`$, and $`72`$ of the $`73`$ tight orbits have an ordering with positive score. For $`k=3`$ the figures are $`416{,}377{,}175{,}897`$ and $`31`$ of $`32`$.

What is true is the symmetrised statement. Put $`\Phi_\Sigma(g)=\sum_{\pi\in S_5}\phi(\pi g)`$. Every one of the $`777`$ symmetrised scores for $`k=4`$ is at most zero, with maximum nonzero value $`-10{,}123{,}179{,}192`$. For $`k=3`$ every one of the $`127`$ is at most zero, with maximum nonzero value $`-4{,}270{,}657{,}376`$.

The five sampled points are exchangeable, so $`\mathbb E[\Phi_\Sigma]=120\,\mathbb E[\phi]`$. Therefore $`\mathbb E[\phi]\le0`$. The proof uses this sum over $`120`$ orderings and never a pointwise sign.

# Proofs of Theorems 1 and 2

## The certificates

| Quantity | $`k=3`$ | $`k=4`$ |
|:---|---:|---:|
| Bound | $`1/49`$ | $`1/81`$ |
| Colours | 3 | 4 |
| Sampled points | 5 | 5 |
| Labelled patterns | 7,159 | 59,417 |
| Orbits | 127 | 777 |
| Tight orbits (value 0) | 32 | 73 |
| Cut rows | 28 | 79 |
| Positive definite blocks | 8 | 14 |
| Largest nonzero symmetrised score | $`-4{,}270{,}657{,}376`$ | $`-10{,}123{,}179{,}192`$ |
| Degree constant $`C_n`$ | 650 | 2942 |

Table 3. The exact certificates. All entries are integers or rationals.

The tight orbits are exactly the patterns that occur in $`C_n`$. For $`C_9`$ the colour of two vertices at cyclic distance $`0,\dots,8`$ is $`(2,1,2,3,0,0,3,2,1)`$. Fixing the first point at $`0`$ and enumerating the other four gives $`73`$ orbits. They equal the zero-score orbits as sets, not only in number. For $`C_7`$ the same enumeration gives $`32`$.

## Proof of Theorem 2 (and of the second certificate for Theorem 1)

Combine the pieces of Section 4. Let $`Q\ge0`$ be the expected total of the squares. Then
``` math
0\ge\mathbb E[\phi]\ge Q+8Z(G)\bigl(n^2F-1\bigr).
```
Suppose $`n^2F>1`$. Then $`G`$ has an edge, so some vertex $`v`$ is not isolated. The root triple $`(v,v,v)`$ has probability $`N^{-3}>0`$ and root type $`(2,2,2)`$. That type carries a positive multiplier, so $`Z(G)>0`$.

The right side is then positive, a contradiction. Hence $`F\le1/n^2`$.  ◻

The case $`N=0`$ is trivial, and no connectedness, minimum degree or limiting argument was used. The sharpness is Proposition 1.

For $`k=3`$ the exact certificate here differs from the one formalised in Lean. Both give the same bound. The Lean statement is below. A graph is a Boolean adjacency function on `Fin N`, and `monoEdges` counts monochromatic edges of the colouring `S`.

    theorem erdos_odd_girth_7_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
        (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) :
        ∃ S : Fin N → Bool, 49 * monoEdges N adj S ≤ N * N

Odd girth at least $`7`$ means simple, triangle-free and without $`5`$-cycles, which is what the hypotheses say. A companion theorem, `c7_blowup_sharp`, proves that the balanced blow-up of $`C_7`$ on $`7m`$ vertices has $`m^2`$ as its exact minimum.

The Lean proof checks colouring coverage exhaustively. It does not prove that its $`127`$-entry list is the complete orbit list. That list was confirmed equal to an independent enumeration.

## Verifier checks

The $`k=4`$ certificate is verified by the script `probe_erdos23_neighbors.py` of pull request 310 (Foundation-0 2026b), which passes in three execution modes and rejects all $`57`$ tampered variants. The certificate was also re-derived independently in exact rational arithmetic.

That computation reproduced all counts above, all fourteen block ranks, positive definiteness of every $`P`$ by successive Schur complements, and the equality of the $`73`$ tight orbits with the cycle support.

Tampering tests were rejected: a doubled cut multiplier, a negative pivot, a changed bound and a diagonal entry raised by $`10^9`$. The shipped acceptance control raises one diagonal entry of the $`k=4`$ matrix $`P`$ by $`1`$ and re-encodes it with a new digest; it is accepted as a different but valid certificate, because the matrix stays positive definite.

# Stability and equality

## Proof of Theorem 3

Let $`n\in\{7,9\}`$ and $`F=(1-\varepsilon)/n^2`$. By Theorems 1 and 2, $`0\le\varepsilon\le1`$. The inequality $`0\ge\mathbb E[\phi]\ge Q-8\varepsilon Z(G)`$ gives $`Q\le 8\varepsilon L`$.

Fix a root vertex $`v`$. Let $`d_v`$ be the probability vector of the flag of a pair of independent uniform vertices, taken relative to $`v`$. Flags are triples $`(p,q,h)`$: two sorted root colours and the colour between the pair.

For the linear functional $`u_{pqh}=n(\mathbf 1_{p=1}+\mathbf 1_{q=1})-4`$ one has
``` math
u^{\mathsf T}d_v=\frac{2n\,d(v)}{N}-4.
```
This is exact, including the case where a sampled vertex equals $`v`$.

Let $`H=RPR^{\mathsf T}`$ be the one-root block. The certificate supplies a rational vector $`w`$ with $`Rw=u`$, found by an exact linear solve. Put $`K_0=w^{\mathsf T}P^{-1}w`$. Since $`P`$ is positive definite, Cauchy-Schwarz gives
``` math
(u^{\mathsf T}d_v)^2=(w^{\mathsf T}R^{\mathsf T}d_v)^2\le K_0\,d_v^{\mathsf T}Hd_v.
```

Average over $`v`$. In the normalisation of the certificate, the one-root square contributes $`\mathbb E_v[d_v^{\mathsf T}Hd_v]\le Q\le8L\varepsilon`$. Since $`u^{\mathsf T}d_v=2n(d(v)/N-2/n)`$, we get
``` math
\mathbb E_v\Bigl[\Bigl(\frac{d(v)}N-\frac2n\Bigr)^2\Bigr]\le\frac{2LK_0}{n^2}\,\varepsilon.
```

Exact rational solves give\
$`2LK_0/n^2\in[649.674310,\,649.674311]`$ for $`n=7`$ and\
$`[2941.048854,\,2941.048855]`$ for $`n=9`$. Rounding up gives $`650`$ and $`2942`$. No optimality is claimed for these constants.  ◻

## Mean square or variance

The left side of Theorem 3 is the mean square deviation from the fixed target $`2/n`$. The variance of $`d(v)/N`$ around its own mean is at most this quantity. The unnormalised degree variance is $`N^2`$ times the variance.

## Why regularity alone is not enough

Equality in Theorem 1 or 2 gives $`\varepsilon=0`$. Every vertex has positive sampling probability, so every vertex has degree exactly $`2N/n`$. This does not by itself identify the blow-up.

Take $`N=2n`$ and a bipartite graph with sides $`\{a_i\}`$ and $`\{b_i\}`$, $`i\in\mathbb Z_n`$, joining $`a_i`$ to $`b_i,b_{i+1},b_{i+2},b_{i+3}`$. It is simple, connected, $`4`$-regular, and $`4=2N/n`$. It has no odd cycle and is not a blow-up of $`C_n`$.

The complete bipartite graph $`K_{m,m}`$ is regular of degree $`N/2`$, not $`2N/n`$, so it does not match. Sparse bipartite regular graphs do. Equality in the bound rules them out because it forces $`D_2(G)=N^2/n^2>0`$, so $`G`$ is not bipartite.

## Proof of Corollary 1

If $`G`$ is a balanced blow-up of $`C_n`$ then $`D_2=N^2/n^2`$ by Proposition 1. Conversely let $`D_2(G)=N^2/n^2`$ with $`N\ge1`$. Then $`G`$ is not bipartite, $`\varepsilon=0`$, and $`G`$ is $`2N/n`$-regular. We show that $`G`$ is a balanced blow-up of $`C_n`$. Only minimum degree at least $`2N/n`$ is used.

<div id="lem:rigid" class="lemma">

**Lemma 2**. *Let $`n\in\{7,9\}`$. Let $`G`$ be non-bipartite with $`N\ge1`$ vertices, odd girth at least $`n`$ and minimum degree at least $`2N/n`$. Then $`G`$ is a balanced blow-up of $`C_n`$.*

</div>

<div class="proof">

*Proof.* *Step 1.* Let $`C=c_0c_1\cdots c_{\ell-1}`$ be a shortest odd cycle, so $`\ell\ge n`$. It is induced. A chord would split $`C`$ into two shorter cycles whose lengths sum to $`\ell+2`$, an odd number, so one of them is odd. Hence each vertex of $`C`$ has exactly two neighbours on $`C`$.

*Step 2.* Let $`x\notin C`$ have two distinct neighbours on $`C`$. The two arcs between them have lengths $`s`$ odd and $`t`$ even with $`s+t=\ell`$. Adding $`x`$ to the odd arc gives an odd cycle of length $`s+2\ge\ell`$, so $`t\le2`$, and $`t=2`$. Any two neighbours of $`x`$ on $`C`$ are therefore at cyclic distance $`2`$.

Three neighbours would sit at positions $`0`$, $`2`$ and $`-2`$. The last two are $`4`$ apart modulo $`\ell`$, which is not $`\pm2`$ for odd $`\ell\ge5`$. So every vertex of $`G`$ has at most two neighbours on $`C`$.

*Step 3.* Count pairs $`(c,x)`$ with $`c\in V(C)`$ and $`cx\in E`$:
``` math
\ell\cdot\frac{2N}{n}\le\sum_{c\in V(C)}d(c)=\sum_{x\in V(G)}|N(x)\cap V(C)|\le2N.
```
So $`\ell\le n`$, hence $`\ell=n`$, and every inequality is an equality. Every vertex has exactly two neighbours on $`C`$, at distance $`2`$. No separate component exists.

*Step 4.* For $`i\in\mathbb Z_n`$ let $`A_i`$ be the set of vertices whose neighbours on $`C`$ are $`c_{i-1}`$ and $`c_{i+1}`$. These sets partition $`V(G)`$, and $`c_i\in A_i`$ so none is empty. Each $`A_i`$ is independent, since two adjacent vertices of $`A_i`$ and $`c_{i-1}`$ would form a triangle.

*Step 5.* Let $`x\in A_i`$, $`y\in A_j`$ and $`xy\in E`$. For all signs $`\sigma,\tau\in\{\pm1\}`$ the sequence $`c_{i+\sigma},x,y,c_{j+\tau}`$ is a walk of length $`3`$. Let $`e`$ be the even arc of $`C`$ between its end points, with $`e=0`$ if they coincide. Joined with that arc it gives a closed odd walk of length $`3+e`$, so $`3+e\ge n`$.

The other arc is odd with length $`n-e\le3`$, and equal end points would give a closed walk of length $`3`$. So $`j-i+(\tau-\sigma)\in\{\pm1,\pm3\}`$ modulo $`n`$ for all signs. Thus $`j-i`$, $`j-i+2`$ and $`j-i-2`$ all lie in $`\{1,3,n-3,n-1\}`$. For $`n=7`$ and $`n=9`$, checking the residues leaves $`j-i=\pm1`$. So edges join only consecutive classes.

*Step 6.* Put $`a_i=|A_i|`$. Every $`x\in A_i`$ satisfies $`2N/n\le d(x)\le a_{i-1}+a_{i+1}`$. Summing over $`i`$ gives $`2N\le\sum_i(a_{i-1}+a_{i+1})=2N`$. Equality holds throughout, so $`a_{i-1}+a_{i+1}=2N/n`$ for all $`i`$, and every vertex is adjacent to all of $`A_{i\pm1}`$.

Subtracting the equations for $`i`$ and $`i+2`$ gives $`a_{i-1}=a_{i+3}`$, so $`a_i=a_{i+4}`$. As $`\gcd(4,n)=1`$, all classes have equal size $`N/n`$. Hence $`n\mid N`$ and $`G`$ is a balanced blow-up of $`C_n`$. ◻

</div>

The unnormalised equality $`0=0`$ at $`N=0`$ is excluded from the statement. The hypothesis $`N\ge1`$ is used where degrees and samples appear.

Equality also forces more. Every five sampled vertices, with repetition, form a colour pattern that occurs in $`C_n`$. This follows from $`\mathbb E[\Phi_\Sigma]=0`$ together with the fact that $`\Phi_\Sigma\le0`$ vanishes only on cycle patterns.

## Polynomial edit-distance stability

Write $`\mathrm{ed}(G)`$ for the least number of edge insertions and deletions that turn $`G`$ into a balanced blow-up of $`C_n`$ on $`N`$ vertices, with class sizes differing by at most one.

<div id="cor:edit" class="corollary">

**Corollary 2**. *Let $`n\in\{7,9\}`$. There is a constant $`K_n`$ such that every graph $`G`$ with $`N\ge1`$ vertices and odd girth at least $`n`$ satisfies
``` math
\mathrm{ed}(G)\le K_n\,\varepsilon^{1/3}N^2,\qquad \varepsilon=1-\frac{n^2D_2(G)}{N^2}.
```*

</div>

<div class="proof">

*Proof.* If $`\varepsilon=0`$, Corollary 1 shows that $`G`$ is a balanced blow-up of $`C_n`$ with equal classes, so $`\mathrm{ed}(G)=0`$. Assume henceforth that $`\varepsilon>0`$ and put $`t=\varepsilon^{1/3}`$, $`C=C_n`$. The numerator of $`\varepsilon=(N^2-n^2D_2(G))/N^2`$ is a positive integer, so $`\varepsilon\ge N^{-2}`$ and $`tN\ge N^{1/3}\ge1`$.

Let $`t_0>0`$ be so small that $`Ct_0+t_0^3<1/n^2`$ and $`(1+C)t_0<4/(n(n+2))`$. If $`t>t_0`$ then $`\mathrm{ed}(G)\le N^2/2\le N^2t/(2t_0)`$, so assume $`t\le t_0`$.

*Degree exceptions.* Let $`B=\{v:|d(v)/N-2/n|>t\}`$. Theorem 3 gives $`|B|t^2/N\le C\varepsilon`$, so $`|B|\le C\varepsilon N/t^2=CtN`$. Put $`H=G-B`$ and $`a=(1+C)t`$. Every $`v\in H`$ has $`d_H(v)\ge(2/n-t)N-|B|\ge(2/n-a)N`$.

*Non-bipartite.* If $`H`$ were bipartite, deleting the at most $`|B|N`$ edges at $`B`$ would give $`D_2(G)\le CtN^2`$. But $`D_2(G)=(1-\varepsilon)N^2/n^2`$, and $`Ct+\varepsilon<1/n^2`$ makes this impossible. So $`H`$ is non-bipartite.

*Shortest odd cycle.* Let $`C_0=c_0\cdots c_{\ell-1}`$ be a shortest odd cycle of $`H`$, so $`\ell\ge n`$. Steps 1 and 2 of Lemma 2 use only that $`C_0`$ is a shortest odd cycle of $`H`$, so $`C_0`$ is induced and every vertex of $`H`$ has at most two neighbours on $`C_0`$.

Counting incidences,
``` math
\ell\Bigl(\frac2n-a\Bigr)N\le\sum_{c\in C_0}d_H(c)=\sum_{x\in H}|N(x)\cap C_0|\le2|H|\le2N.
```
If $`\ell\ge n+2`$ this forces $`a\ge4/(n(n+2))`$, contrary to the choice of $`t_0`$. So $`\ell=n`$, and the same count gives
``` math
\sum_{x\in H}\bigl(2-|N(x)\cap C_0|\bigr)=2|H|-\sum_{c\in C_0}d_H(c)\le naN.
```

*Count exceptions.* Let $`E`$ be the set of vertices $`x\in H`$ with fewer than two neighbours on $`C_0`$. Each contributes at least $`1`$ to the sum above, so $`|E|\le naN`$. Every vertex of $`C_0`$ has exactly two neighbours on $`C_0`$, so $`V(C_0)\cap E=\emptyset`$. Put $`T=B\cup E`$, so $`|T|\le(C+n(1+C))tN`$, and $`H'=H-E=G-T`$.

*Classes.* Every $`x\in H'`$ has exactly two neighbours on $`C_0`$, at distance $`2`$. Define $`A_i`$ as in Step 4 of Lemma 2, with $`A_i\subseteq H'`$. These are nonempty (since $`c_i\in A_i`$), pairwise disjoint, independent, and cover $`H'`$. Step 5 uses only odd girth at least $`n`$ of $`G`$, so edges of $`G[H']`$ join only consecutive classes.

Put $`a_i=|A_i|`$ and $`a'=(n+1)a`$. Each $`x\in A_i`$ has $`d_{H'}(x)\ge d_H(x)-|E|\ge(2/n-a')N`$ and $`d_{H'}(x)\le a_{i-1}+a_{i+1}`$. Since $`\sum_i(a_{i-1}+a_{i+1})=2|H'|\le2N`$ and each term is at least $`(2/n-a')N`$, each term is at most $`2N/n+(n-1)a'N`$.

With $`\beta=(n-1)a'`$ this gives
``` math
\bigl|a_{i-1}+a_{i+1}-2N/n\bigr|\le\beta N\quad\text{for all }i,
```
and subtracting the relations for $`i`$ and $`i+2`$ gives $`|a_i-a_{i+4}|\le2\beta N`$. As $`\gcd(4,n)=1`$, any two classes are joined by at most $`n-1`$ such steps, so $`|a_i-a_j|\le2(n-1)\beta N`$ for all $`i,j`$.

Hence $`|a_i-|H'|/n|\le2(n-1)\beta N`$ and $`|a_i-N/n|\le\gamma tN`$ for a constant $`\gamma=O_n(1)`$, using $`|T|=O_n(tN)`$.

*Rebuilding.* Choose integers $`s_i\in\{\lfloor N/n\rfloor,\lceil N/n\rceil\}`$ with $`\sum s_i=N`$. Then $`|a_i-s_i|\le\gamma tN+1\le(\gamma+1)tN`$. Keep $`\min(a_i,s_i)`$ vertices of $`A_i`$ in place and call the others, together with $`T`$, moved. The moved vertices fill the deficits, so each target class $`P_i`$ has size $`s_i`$.

The number $`m`$ of moved vertices satisfies $`m\le|T|+n(\gamma+1)tN=O_n(tN)`$. Let $`G^*`$ be the balanced blow-up of $`C_n`$ with classes $`P_i`$.

*Edit cost.* Pairs with a moved endpoint number at most $`mN`$. For a pair of kept vertices, $`G`$ has no edge unless the classes are consecutive, as does $`G^*`$.

A kept $`x\in A_i`$ is adjacent in $`G^*`$ to every kept vertex of $`A_{i\pm1}`$ and in $`G`$ to at least $`d_{H'}(x)-m`$ of them, so it contributes at most $`(a_{i-1}+a_{i+1})-d_{H'}(x)+m\le(\beta+a')N+m`$ differences.

Altogether
``` math
\mathrm{ed}(G)\le mN+N\bigl((\beta+a')N+m\bigr)=O_n(tN^2).
```
Combined with the case $`t>t_0`$ this gives a constant $`K_n`$ for all $`G`$. ◻

</div>

## What is not proved

Corollary 2 proves the rate $`\varepsilon^{1/3}`$ and no more. The exponent $`1/3`$ comes from the Chebyshev split and is not claimed to be optimal. The linear rate $`\mathrm{ed}(G)\le c_n\varepsilon N^2`$, and the optimal exponent, are open.

# Triangle-free graphs with few pentagons

This section concerns $`k=2`$. The lift uses colours $`\{0,1,2\}`$ with only $`(1,1,1)`$ and $`(0,1,1)`$ forbidden, since $`5`$-cycles are allowed. There are $`19{,}091`$ labelled patterns in $`279`$ orbits.

## Normalisation of the pentagon count

Let $`v_0,\dots,v_4`$ be independent uniform vertices and let $`W_5`$ be the probability that $`v_0v_1,v_1v_2,v_2v_3,v_3v_4,v_4v_0`$ are all edges. In a triangle-free graph a closed walk of length $`5`$ visits five distinct vertices, because a repeat would split off a closed odd walk of length $`3`$ or $`1`$.

Each $`5`$-cycle gives $`5`$ starting points and $`2`$ directions, so
``` math
W_5=\frac{10\,\#C_5}{N^5}.
```
The Lean theorem assumes $`60000\,\#C_5\le N^5`$, that is $`W_5\le1/6000`$. The exact certificate assumes $`W_5\le1/5050`$, that is $`\#C_5\le N^5/50500`$. The ratio is $`60000/50500=120/101\approx1.19`$, a modest gain.

## The threshold theorem

The balanced blow-up of $`C_5`$ has $`\#C_5=N^5/3125`$. The certified threshold is $`25/404`$ of that, about $`6.2`$ percent. The certificate has $`14`$ cut rows, $`9`$ positive definite matrices of ranks $`20,16,22,17,24,14,18,27,15`$, and every symmetrised score is strictly negative, the largest being $`-2{,}736{,}240`$.

The argument is that of Section 4. With the extra term $`\nu(1-5050\,I_5)`$, where $`I_5`$ indicates a closed $`5`$-walk on the five positions, taking expectations gives
``` math
0>\mathbb E[\phi]\ge Q+8Z(G)(25F-1)+\nu\bigl(1-5050\,W_5\bigr).
```
The pentagon multiplier in the certificate is the exact rational $`\nu=3672335/1>0`$, so $`\nu\ge0`$ and $`\nu(1-5050\,W_5)\ge0`$ when $`W_5\le1/5050`$.

The verifier `probe_erdos23_neighbors.py` checks $`\nu\ge0`$ explicitly, without a bare assertion, and its tamper suite rejects a negative $`\nu`$.

If $`F\ge1/25`$ and $`W_5\le1/5050`$, every term on the right is nonnegative, which is impossible.

In fact the certificate yields $`D_2(G)<N^2/25`$ for $`N\ge1`$ in that range.

## The trade-off

For a triangle-free graph, $`S`$ is the probability that $`(c(x,y),c(x,z),c(y,z))=(1,2,2)`$. Then $`S=0`$ exactly when $`G`$ has no $`5`$-cycle, and $`10\,\#C_5/N^5\le S`$. Theorem 4 says $`D_2/N^2\le1/49+\frac25S`$.

The proof uses $`96`$ cut rows, nine positive definite matrices and a signed correction, which we now state. Here $`n_{122}`$ counts triples of the five positions with unordered colours $`122`$, so $`\mathbb E[n_{122}]=30S`$ because each of the ten triples has probability $`3S`$ (a factor $`3`$ for the choice of which pair is the edge).

This is the dedicated trade-off certificate ($`96`$ cut rows, $`9`$ blocks, $`8`$ root types), distinct from the $`28`$-row certificate of Theorem 1. The inequality below is checked across all $`279`$ orbits of the triangle-free lift.

Let $`\alpha=2/5`$, let $`\phi`$ be the total score of Section 4 with $`n=7`$, and let $`\Phi_\Sigma`$ be its sum over the $`120`$ orderings.

With $`\ell_0=3{,}400{,}719`$, the verified statement is that for each of the symmetrised patterns
``` math
\Phi_\Sigma(g)-960\cdot49\cdot\alpha\,\ell_0\,\frac{n_{122}(g)}{30}\le0 \qquad (1)
```
This is checked exactly for every pattern by the function `tradeoff` of the script `probe_erdos23_neighbors.py` in pull request 310 (Foundation-0 2026b).

The correction enters with a minus sign, so it weakens the left side of the score and allows $`S`$ to pay for an excess of $`F`$.

Take expectations of (1), using $`\mathbb E[\Phi_\Sigma]=120\,\mathbb E[\phi]`$ and the bound of Section 4 with $`n=7`$:
``` math
960\cdot49\,\alpha\,\ell_0\,S\ \ge\ \mathbb E[\Phi_\Sigma]\ \ge\ 120\,Q+960\,Z(G)\bigl(49F-1\bigr).
```
By exchangeability, $`Z(G)=\sum_t(L_t/a_t)\Pr([t])`$ over the eight unordered root types, where $`L_t`$ is the total multiplier of type $`t`$, $`a_t`$ counts its ordered variants, and $`\ell_0=\min_tL_t/a_t`$.

The eight values $`L_t/a_t`$ are not stored in the payload (digest in Table 7); the verifier computes them from the embedded cut multipliers and root types, and checks that every root type occurs and that $`\ell_0>0`$. The type probabilities sum to $`1`$, so $`Z(G)\ge\ell_0`$.

If $`49F\le1`$ the claim is immediate since $`S\ge0`$. If $`49F>1`$, then $`Q\ge0`$ and $`Z(G)\ge\ell_0`$ give $`960\,\ell_0(49F-1)\le960\cdot49\,\alpha\,\ell_0S`$, that is $`49F-1\le49\alpha S`$, which is $`F\le1/49+\alpha S`$.

For the balanced blow-up of $`C_5`$, $`S=\frac25\cdot\frac15=\frac2{25}`$. Any valid slope $`\alpha`$ must satisfy $`\alpha\ge(1/25-1/49)/(2/25)=12/49`$. The certified slope exceeds this floor by the factor $`49/30`$. Floating-point searches reached feasibility near slope $`0.3495`$ and infeasibility at $`0.332`$. These are numerical hints, not bounds.

# Obstructions and barriers

## An order-6 wall at $`k=2`$

A six-point version of the plain edge and non-edge method fails for the implemented family of rows. The witness is an exact pseudo-distribution on six-vertex triangle-free graphs with $`38`$ positive weights.

The implemented rows are those built in function `checkcuts` of the verifier `verify_erdos23.py`, in the directory `studies/erdos23-odd-girth-7-sharp` of pull request 309 (Foundation-0 2026a), commit `1b0c483` (file SHA-256 in Table 7).

The witness consists of the $`38`$ positive graph weights in the list `samples` of that verifier. Its function `audit()` enumerates vertex permutations, checks the required positivity conditions and constructs the conditional integer tables passed to `checkcuts(k, C)`. So the table `C` is derived from the witness and is not the witness itself.

The verifier then computes, in exact rational arithmetic, the minimum over root subsets of the recolouring ratio and asserts
``` math
\frac{3728561333}{80150983996}>\frac{93}{2000}>\frac1{25}.
```
The first inequality is $`2000\cdot3728561333-93\cdot80150983996=3{,}081{,}154{,}372>0`$.

The best constant the implemented rows can certify against this pseudo-distribution is therefore at least $`93/2000`$. So the implemented rows cannot prove $`93/2000`$, and hence cannot prove $`1/25`$.

The scope is narrow. This concerns one implemented family of rows at $`k=2`$, and no other order-6 relaxation. It is exact computation that anyone can rerun, not a kernel-checked result. That the blindness of non-edges to common neighbours causes the wall is an interpretation.

## The sharp three-point colour barrier

Suppose every positive colour is at most $`c`$, so the alphabet is $`\{0,1,\dots,c\}`$ with $`c+1`$ colours. A rule reads three pairwise colours, and a closed walk through three points concatenates three walks, so its length is at most $`3c`$. If $`3c<2k-1`$, no three-point rule can forbid $`C_{2k-1}`$, whose blow-up has $`D_2/N^2=1/(2k-1)^2>1/(2k+1)^2`$.

Hence $`c_{\min}(k)=\lceil(2k-1)/3\rceil`$ is a barrier.

It is sharp: for $`c_{\min}\le k-1`$, vertices $`0,d_1,d_1+d_2`$ of $`C_{2k-1}`$ with $`d_1+d_2+d_3=2k-1`$ and all $`d_i\le c`$ give a forbidden triple.

The verifier checks $`c_{\min}(k)`$ directly on the cycle for $`k=3,\dots,10`$.

At $`k=4`$ the barrier survives: colours $`\{0,1,2\}`$ give sums at most $`6<7`$, so $`C_7`$ needs colour $`3`$, exposed by $`(2,2,3)`$ and $`(1,3,3)`$.

It does not survive at $`k=5,6`$. At $`k=5`$ the four colours $`\{0,1,2,3\}`$ already forbid $`C_9`$ through the vertices $`0,3,6`$ and the triple $`(3,3,3)`$. At $`k=6`$ the five colours $`\{0,1,2,3,4\}`$ already forbid $`C_{11}`$ through the vertices $`0,3,7`$ and the triple $`(3,4,4)`$.

| $`k`$ | $`C_{2k-1}`$ | $`c_{\min}=\lceil(2k-1)/3\rceil`$ | Minimal forbidden triple on $`C_{2k-1}`$ | Detected by $`k-2`$ positive colours? |
|---:|:---|---:|:---|:---|
| 3 | $`C_5`$ | 2 | $`(1,2,2)`$ | no |
| 4 | $`C_7`$ | 3 | $`(2,2,3)`$ or $`(1,3,3)`$ | no |
| 5 | $`C_9`$ | 3 | $`(3,3,3)`$ | yes |
| 6 | $`C_{11}`$ | 4 | $`(3,4,4)`$ | yes |

Table 4. The sharp three-point colour barrier. Positive colours at most $`c<c_{\min}(k)`$ cannot forbid $`C_{2k-1}`$. Checked on the cycle for $`k=3,\dots,10`$.

The claim is about three-point rules in this colour semantics. It is not a lower bound on what every proof or encoding needs.

An earlier prediction that $`k=4`$ would need at least seven sampled points was wrong: five points suffice.

## Spectral and neighbourhood bounds on cycles

For a $`d`$-regular graph, $`D_2(G)\ge N(d+\lambda_{\min})/4`$. On $`C_n`$ this gives $`D_2/N^2\ge(1-\cos(\pi/n))/(2n)`$. The simple neighbourhood cut, which puts the two neighbours of a vertex on one side, leaves $`n-4`$ monochromatic edges and gives $`(n-4)/n^2`$.

| $`n`$ | Spectral lower bound | True $`D_2/N^2`$ | Neighbourhood cut |
|------:|:--------------------:|:----------------:|:-----------------:|
|     5 |     $`0.019098`$     |     $`1/25`$     |     $`1/25`$      |
|     7 |     $`0.007073`$     |     $`1/49`$     |     $`3/49`$      |
|     9 |     $`0.003350`$     |     $`1/81`$     |     $`5/81`$      |

Table 5. Bounds on the balanced $`C_n`$ blow-up. Spectral values are rounded down.

The spectral bound is strictly below the truth for $`n=5,7,9`$, and the neighbourhood cut is tight only at $`n=5`$. The comparison shows that these two elementary tools do not recover $`1/n^2`$. It does not exclude every spectral certificate.

## Numerical context

These are floating-point solver outputs, and a negative margin means only that no certificate was found. Four-point lifts gave a margin of $`+2.97\times10^{-4}`$ at $`1/60`$ and $`-1.58\times10^{-2}`$ at $`1/70`$ for $`k=4`$, and negative margins at the targets $`1/81`$ ($`k=5`$) and $`1/121`$ ($`k=6`$).

These were weaker exploratory targets, above the conjectured sharp values $`1/121`$ and $`1/169`$, so they tested weaker bounds first.

A five-point lift for $`k=5`$ has $`3{,}632`$ orbits and $`22`$ blocks, the largest of size $`66`$. Only the first round of cut generation, with $`83`$ starting cuts, was recorded, at margin about $`-2.9\times10^{-3}`$ for $`1/121`$. That is inconclusive, and no certificate for $`k=5`$ exists here.

## Screening of named graphs

We computed exact $`D_2`$ for $`19`$ vertex-transitive and other classical graphs with uniform weights. The ratio is $`(D_2/N^2)`$ divided by $`1/g^2`$, where $`g`$ is the odd girth. Only odd cycles reach ratio $`1`$. The closest other graph is the circulant $`C_{13}(1,5)`$ at $`150/169`$.

All $`19`$ rows were reproduced independently, with a different cut algorithm and a different odd-girth algorithm.

| Graph                     | $`N`$ | $`g`$ | $`D_2`$ | $`D_2/N^2`$ |    Ratio    |
|:--------------------------|------:|------:|--------:|:-----------:|:-----------:|
| $`C_5`$                   |     5 |     5 |       1 |  $`1/25`$   |    $`1`$    |
| Petersen                  |    10 |     5 |       3 |  $`3/100`$  |   $`3/4`$   |
| Clebsch                   |    16 |     5 |       8 |  $`1/32`$   |  $`25/32`$  |
| Möbius ladder $`M_8`$     |     8 |     5 |       2 |  $`1/32`$   |  $`25/32`$  |
| Circulant $`C_{13}(1,5)`$ |    13 |     5 |       6 |  $`6/169`$  | $`150/169`$ |
| $`C_7`$                   |     7 |     7 |       1 |  $`1/49`$   |    $`1`$    |
| $`GP(7,2)`$               |    14 |     5 |       4 |  $`1/49`$   |  $`25/49`$  |
| Möbius ladder $`M_{12}`$  |    12 |     7 |       2 |  $`1/72`$   |  $`49/72`$  |
| Circulant $`C_{17}(1,4)`$ |    17 |     5 |       8 |  $`8/289`$  | $`200/289`$ |
| Coxeter                   |    28 |     7 |       6 |  $`3/392`$  |   $`3/8`$   |
| Kneser $`KG(7,3)`$        |    35 |     7 |      10 |  $`2/245`$  |   $`2/5`$   |
| $`C_9`$                   |     9 |     9 |       1 |  $`1/81`$   |    $`1`$    |
| Möbius ladder $`M_{16}`$  |    16 |     9 |       2 |  $`1/128`$  | $`81/128`$  |
| Circulant $`C_{21}(1,8)`$ |    21 |     7 |       6 |  $`2/147`$  |   $`2/3`$   |
| Circulant $`C_{25}(1,7)`$ |    25 |     7 |       8 |  $`8/625`$  | $`392/625`$ |
| $`GP(9,2)`$               |    18 |     5 |       5 |  $`5/324`$  | $`125/324`$ |
| $`GP(13,5)`$              |    26 |     7 |       6 |  $`3/338`$  | $`147/338`$ |
| $`C_{11}`$                |    11 |    11 |       1 |  $`1/121`$  |    $`1`$    |
| Möbius ladder $`M_{20}`$  |    20 |    11 |       2 |  $`1/200`$  | $`121/200`$ |

Table 6. Exact values for the 19 screened graphs. The table covers uniform vertex weights only.

Not computed: the Hoffman-Singleton graph, $`KG(9,4)`$ and optimal non-uniform weights.

## The maximum cut view

$`D_2(G)=|E|-\mathrm{MaxCut}(G)`$. This is the frustration index of the signed graph with every edge negative. With the Ising energy $`H(\sigma)=\sum_{uv\in E}\sigma_u\sigma_v`$ one has $`H=2M-|E|`$ for $`M`$ monochromatic edges, so $`D_2=(\min H+|E|)/2`$.

Theorems 1 and 2 therefore say $`\mathrm{MaxCut}(G)\ge|E|-N^2/n^2`$ for odd girth at least $`n\in\{7,9\}`$. The identity was also checked on all $`64`$ labelled graphs on four vertices. Bounds transfer to signed graphs only when the underlying graph meets the odd-girth hypothesis.

# Open problems

Each question has a falsifier.

1.  Does odd girth at least $`11`$ give $`D_2\le N^2/121`$? A weighted graph of odd girth at least $`11`$ above $`1/121`$ would refute it.

2.  Do $`k`$ colours and five points suffice for every $`k\ge3`$? At $`k=5`$ the four colours $`\{0,1,2,3\}`$ already forbid $`C_9`$ through $`(3,3,3)`$, so whether four or five colours suffice for $`D_2\le N^2/121`$ is open. An exact pseudo-distribution blocking the full row family at $`k=5`$ would refute the five-colour claim.

3.  Does $`D_2=(1-\varepsilon)N^2/n^2`$ force the linear rate $`\mathrm{ed}(G)\le c_n\varepsilon N^2`$? A family with $`\varepsilon\to0`$ and $`\frac{\mathrm{ed}(G)}{\varepsilon N^2}\to\infty`$ would refute it. The polynomial rate $`\varepsilon^{1/3}`$ is Corollary 2, and the optimal exponent is also open.

4.  Is $`12/49`$ the true slope in Theorem 4? A triangle-free graph above $`1/49+\frac{12}{49}S`$ would refute it.

5.  Does $`N^2/25`$ hold for all triangle-free graphs? This is Erdős Problem 23. Any triangle-free graph with $`D_2>N^2/25`$ settles it.

## What the method opens

The $`k=4`$ certificate is a finite check with $`777`$ pattern orbits, which makes a Lean proof of Theorem 2 a concrete engineering task. The five-colour $`k=5`$ lift probed above has $`3{,}632`$ pattern orbits, while whether the four-colour lift already excluding $`C_9`$ suffices remains open.

For $`k=2`$ the pentagon theorem restricts the unresolved range to triangle-free graphs with $`\#C_5>N^5/50500`$ and $`S>12/245`$. Closing either range, or raising the threshold, narrows Problem 23 without solving it.

# Artifacts

All checks are exact: integer and rational arithmetic with no floating point inside any verifier. The certificate hashes are SHA-256 values of the certificate payloads.

The JSON file `ERDOS23_NEIGHBORS_CERT.json` is only the summary and digest manifest.

The verifier script of pull request 310 embeds the four rational certificate inputs, and derives the stability vectors and the normalized trade-off weights from them by exact arithmetic. Pull request 309 separately carries its own Lean proof files and the order-6 verifier. Two public pull requests of the Foundation-0 math0 repository carry the artifacts.

Pull request 309 (commit `1b0c483`) holds the Lean files, the pentagon theorem at $`N^5/60000`$ and the verifier `verify_erdos23.py`, which contains the order-6 obstruction.

Pull request 310 (commit `92341fd1`) holds the self-contained verifier `probe_erdos23_neighbors.py` and its certificate summary and digest manifest, with the $`k=3`$ and $`k=4`$ certificates, the $`N^5/50500`$ threshold, the trade-off, the stability solves for the constants $`650`$ and $`2942`$, and the screening of $`19`$ graphs.

That verifier passes in three execution modes and rejects $`57`$ of $`57`$ tampered variants, including a negative pentagon multiplier.

| Item | SHA-256 |
|:---|:---|
| Pull request 310, commit `92341fd1e8456abdf56422e90db7d8ccd876ad71`: `probe_erdos23_neighbors.py` (verifier with embedded payloads) | `bd969f16f62327684c96e929b52b91279c248867257eff58fd6aa32e03af01db` |
| Pull request 310: `ERDOS23_NEIGHBORS_CERT.json` (summary and digest manifest) | `f9c071eb5f8baacfbff3a9734a401fd57ef956f83948a254e85d8a53372cc947` |
| Pull request 310: $`k=3`$ certificate payload | `4ef3c8989d23ac8cb9118ecedacfb469e3c973ea49eb0da34fb7b66214d9f164` |
| Pull request 310: $`k=4`$ certificate payload | `11e5779d38f82521272609b004581db7e711c043ef27fc16d5684c9d8ce10bd8` |
| Pull request 310: pentagon threshold payload | `58ea1e9d85678491261f3fd299e5f0b9332af4a284f4d5edb52950ed87fc7a4a` |
| Pull request 310: trade-off payload | `4cebfd551b1f3ee2d70af7a8d52b8058ca8322faa6d9bc8e9062dda78039b9e8` |
| Pull request 309, commit `1b0c483d36901ba8de97d1b3a0913701347383f0`: Lean file, main theorems | `3a87461138b740105b099a5ac89083c6e56f68656984534dbc79ed3c07a574ce` |
| Pull request 309: verifier `verify_erdos23.py` | `0d0424f53ad7326e1adb3969262c1f77a599c69a2c670944fdde1793841a708b` |

Table 7. Public artifact hashes, by pull request.


The certificates were checked independently, and the checks are described above. The discovery history of the numerical searches was not replicated and is not used in any proof.

<div id="refs" class="references csl-bib-body hanging-indent">

<div id="ref-AES74" class="csl-entry">

Andrásfai, Béla, Paul Erdős, and Vera T. Sós. 1974. “On the Connection between Chromatic Number, Maximal Clique and Minimal Degree of a Graph.” *Discrete Math.* 8: 205-18.

</div>

<div id="ref-BCL21" class="csl-entry">

Balogh, József, Felix Christian Clemen, and Bernard Lidický. 2021. *Max Cuts in Triangle-Free Graphs*. <https://arxiv.org/abs/2103.14179>.

</div>

<div id="ref-BCL22" class="csl-entry">

Balogh, József, Felix Christian Clemen, and Bernard Lidický. 2022. *10 Problems for Partitions of Triangle-Free Graphs*. <https://arxiv.org/abs/2203.15764>.

</div>

<div id="ref-Bloom23" class="csl-entry">

Bloom, Thomas F. 2026. *Erdős Problems, Problem 23*. <https://www.erdosproblems.com/23>.

</div>

<div id="ref-Erd86" class="csl-entry">

Erdős, Paul. 1986. “Two Problems in Extremal Graph Theory.” *Graphs Combin.* 2: 189-90.

</div>

<div id="ref-EFPS88" class="csl-entry">

Erdős, Paul, Ralph Faudree, János Pach, and Joel Spencer. 1988. “How to Make a Graph Bipartite.” *J. Combin. Theory Ser. B* 45 (1): 86-98.

</div>

<div id="ref-EGS92" class="csl-entry">

Erdős, Paul, Ervin Győri, and Miklós Simonovits. 1992. “How Many Edges Should Be Deleted to Make a Triangle-Free Graph Bipartite?” In *Sets, Graphs and Numbers*, vol. 60. Colloq. Math. Soc. János Bolyai. North-Holland.

</div>

<div id="ref-Feru26" class="csl-entry">

Ferudun, Alper. 2026. *The Erdős $`n^2/25`$ Max-Cut Conjecture for Small Multiples of Five, via a Per-Root-MaxCut Envelope and Blow-up Integrality*. <https://arxiv.org/abs/2606.28041>.

</div>

<div id="ref-Math0PR" class="csl-entry">

Foundation-0. 2026a. *Add End-to-End Lean 4 Proof of the Odd-Girth-7 Bipartization Bound ($`N^2/49`$) and the Low Five-Cycle Bound*. <https://github.com/Foundation-0/math0/tree/1b0c483d36901ba8de97d1b3a0913701347383f0/studies/erdos23-odd-girth-7-sharp>.

</div>

<div id="ref-Math0PR2" class="csl-entry">

Foundation-0. 2026b. *Add Exact Girth-9 Bipartization Certificates and Future-Back Unlocks*. <https://github.com/Foundation-0/math0/tree/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability>.

</div>

<div id="ref-FHM21" class="csl-entry">

Fox, Jacob, Zoe Himwich, and Nitya Mani. 2021. *Making an $`H`$-Free Graph $`k`$-Colorable*. <https://arxiv.org/abs/2102.10220>.

</div>

<div id="ref-FS13" class="csl-entry">

Füredi, Zoltán, and Miklós Simonovits. 2013. *The History of Degenerate (Bipartite) Extremal Graph Problems*. <https://arxiv.org/abs/1306.5167>.

</div>

</div>
