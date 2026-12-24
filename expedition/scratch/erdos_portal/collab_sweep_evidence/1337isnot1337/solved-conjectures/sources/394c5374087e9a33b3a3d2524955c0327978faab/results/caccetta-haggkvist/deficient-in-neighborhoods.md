# Cycles inside deficient in-neighborhoods

[Issue 302](https://github.com/1337isnot1337/solved-conjectures/issues/302) · [ProofAtlas importance rank 432](https://www.proofatlas.ai/open-problems/#problem-caccetta-haggkvist-conjecture-on-directed-girth) · 14 December 2026

**Partial theorem.** Let $`D`$ be an oriented graph on $`3r`$ vertices, each of outdegree $`r\ge1`$ and indegree at least $`r-1`$. Call a vertex *deficient* if its indegree is exactly $`r-1`$. If $`D`$ has no directed triangle, some deficient vertex has a directed cycle among its deficient in-neighbors.

Thus it suffices for the triangle conclusion that **each** deficient in-neighborhood be acyclic. The whole deficient graph may contain cycles of arbitrary length, with no bound on the number of arcs between a cycle and other vertices. The earlier [equality proof](PROOF.md) assumed acyclicity of the deficient graph. The [cycle-core argument](CYCLE-CORES.md) allowed certain cyclic components.

The idea is to follow sources inside in-neighborhoods of minimum weight. On the resulting cycle, nonadjacency to one vertex is equivalent to sending an arc to the preceding vertex. This identifies a cyclic interval graph. Two nonadjacent vertices of that graph then forbid disjoint sets of targets to any common successor.

## One weight for all subsets

Write $`N^-(T)`$ for the union of the in-neighborhoods of the vertices in $`T`$, without removing $`T`$. In any nonempty oriented graph there is a probability distribution $`p`$ on the vertices satisfying simultaneously

```math
 p(N^-(T)\setminus T)\ \ge\ p(T)
 \qquad\text{whenever }T\subseteq N^-(v)\text{ for some }v.
 \tag{1}
```

We use [Seymour's second-neighborhood theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026), Theorem 1.1, also proved by [Bourneuf, Charbit, Coulomb and Thomassé](https://arxiv.org/abs/2611.32872). Every nonempty oriented graph has a vertex with at least as many vertices at distance exactly two from it as at distance one.

If no such distribution exists, finite minimax applied to the payoffs $`1_T-1_{N^-(T)\setminus T}`$ gives a distribution on pairs $`(T,v)`$ whose expected payoff is strictly positive at every vertex. Approximation by rationals preserves these strict inequalities. Clear denominators to obtain a nonempty list of pairs $`(T_i,v_i)`$, with repetitions, such that for each vertex $`x`$,

```math
 \#\{i:x\in T_i\} \gt \#\{i:x\in N^-(T_i)\setminus T_i\}.
```

Make an oriented graph on the list positions, putting $`i\to j`$ if $`v_i\in T_j`$. Each such arc projects to $`v_i\to v_j`$, so there are no loops or opposite arcs. A position $`j`$ at distance exactly two from $`i`$ has $`v_i\notin T_j`$ but $`v_i\in N^-(T_j)`$, by the mark of the intermediate position. The strict inequality at $`x=v_i`$ contradicts Seymour at every position. This proves (1). The list argument uses strict inequalities only for the proposed separating distribution. No positivity assumption on all coordinates of $p$ is needed.

## Consequences of equality

Assume the hypotheses of the theorem and that there is no directed triangle. Let $`S`$ be the positive support of $`p`$ in (1). For any vertex $`x`$ define three subsets of $`S`$ by

```math
 B_x=S\cap N^-(x),\qquad C_x=S\cap(\{x\}\cup N^+(x)),\qquad
 U_x=S\setminus(B_x\cup C_x).
```

For $`B\subseteq S`$ put $`F(B)=B\cup(S\cap N^-(B))`$. There is no arc from $`C_x`$ to $`B_x`$, by the exclusions of digons and directed triangles. Applying (1) to $`B_x`$ gives

```math
 2p(B_x)\le p(F(B_x))\le 1-p(C_x).
```

Summing $`2p(B_x)+p(C_x)`$ over all $`x`$ gives $`\sum_{s\in S}p_s(2r+1+d^-(s))\ge 3r`$. Hence every vertex of $`S`$ is deficient. Positivity on $`S`$ gives, for **every** vertex $`x`$,

```math
 p(U_x)=p(B_x),\qquad F(B_x)=S\setminus C_x.
 \tag{2}
```

In particular, any two nonadjacent distinct vertices in $`S`$ have two-step paths in both directions **inside** $`S`$. For $`s\in S`$, the vertices $`x`$ with $`s\in U_x`$ are precisely its $`r`$ nonneighbors in the full graph. By (2), $`s`$ reaches each of them via a vertex in $`S`$.

No $`B_y`$ is empty. Otherwise (2) gives $`C_y=S`$. Each $`s\in S`$ sends all its arcs into $`W=V(D)\setminus(\{y\}\cup N^-(y))`$ by triangle-freeness and orientation. Then all its $`r`$ nonneighbors are in $`W`$ too, since each is reached in two steps through another support vertex, whose arcs also end in $`W`$. Since $`|W|\le2r`$, these two sets exhaust $`W`$. In particular $`s\notin W`$. This holds for every $`s\in S`$, so $`C_y=S`$ forces $`S=\{y\}`$. An out-neighbor $`x`$ of $`y`$ then has $`p(B_x)=1`$, contradicting (2).

Also $`D[S]`$ is strongly connected. Otherwise choose a source strongly connected component $`T`$. Every pair across distinct components must be adjacent by the two-step property. Thus $`T\subseteq N^-(v)`$ for any $`v\in S\setminus T`$, while $`p(N^-(T)\setminus T)=0`$, contradicting (1).

## The cycle of minimum incoming mass

Suppose, for a contradiction, that each $`D[B_x]`$ with $`x\in S`$ is acyclic. Choose $`x`$ minimizing $`p(B_x)`$ over $`S`$. Take a source $`y`$ of $`D[B_x]`$. No predecessor of $`y`$ in $`S`$ belongs to $`B_x`$ by the source property, or to $`C_x`$ by triangle-freeness and orientation. Hence $`B_y\subseteq U_x`$. Minimality and (2) give $`B_y=U_x`$, and $`y`$ is another minimizer. Repetition in this finite process produces a directed cycle of distinct vertices $`v_0,\ldots,v_{L-1}`$ with

```math
 B_{v_i}=U_{v_{i+1}} \qquad (i\bmod L).
 \tag{3}
```

Here $`L\ge4`$. In the cycle order, the arcs between its vertices are exactly the forward offsets congruent to one modulo three, with offsets taken from 1 to $`L-1`$. To see this, write $`a_i(d)`$ for the indicator of $`v_i\to v_{i+d}`$. The nonadjacency indicator at distance $`d\ge1`$ is $`a_i(d-1)`$ by (3), with $`a_i(0)=0`$. For $`2\le d\le L-1`$, the reverse arc indicator is $`a_i(d-2)`$ by applying (3) first to the reverse arc and then to nonadjacency. Thus

```math
 a_i(d)=1-a_i(d-1)-a_i(d-2),\qquad a_i(1)=1 .
```

At offset $`L-1`$ the reverse arc is present, giving $`L=3k+1`$ for some $`k\ge1`$. Relabel $`v_i`$ by $`ki\bmod L`$. This is a permutation, and the offsets $`1,4,\ldots,3k-2`$ become $`k,k-1,\ldots,1`$. Write $`R`$ for the cycle vertices in these new coordinates. They send arcs exactly one through $`k`$ steps forward among themselves. Intervals below are inclusive and cyclic.

## Why the cycle exhausts the support

For $`w\in S\setminus R`$, partition $`R`$ into $`X,Y,Z`$ according as $`w`$ sends an arc to, receives an arc from, or is nonadjacent to the cycle vertex. By (3) and the relabeling,

```math
 Z=X+k,\qquad (X+[1,k])\cap Y=\varnothing .
 \tag{4}
```

The second relation excludes a directed triangle. No vertex has $`X=\varnothing`$. All such vertices would receive from the entire cycle by (4), and could send to neither the cycle nor any vertex sending to the cycle. Indeed an arc to such a vertex would complete a directed triangle with its target on the cycle. This contradicts strong connectivity.

Suppose $`Y\ne\varnothing`$. Fix $`y\in Y`$ and read the cyclic positions after $`y`$ as $`1,\ldots,3k`$. None of the last $`k`$ positions is in $`X`$ by (4). Let $`a`$ be the first member of $`X`$. Positions $`a+1,\ldots,a+k-1`$ cannot be in $`Y`$ or in $`X+k`$, so they are in $`X`$. Here $`a\le 2k`$, and there is no wraparound contribution to $`X+k`$ from the last $`k`$ positions. The next $`k`$ positions after this run belong to $`Z`$ by the shift in (4). There is no room for another member of $`X`$, since $`a+2k>2k`$. We have, writing $`i=a-1`$ in cyclic coordinates,

```math
 X=[i+1,i+k],\qquad Z=[i+k+1,i+2k],\qquad Y=[i-k,i].
 \tag{5}
```

If $`Y=\varnothing`$, adding $`k`$ interchanges $`X`$ and its complement. Since $`\gcd(k,L)=1`$, this forces $`L`$ even and $`X`$ to be one parity class in cyclic coordinates. Such a vertex receives no arc from $`R`$ and cannot receive from a vertex of type (5) either. Indeed its $`X`$ meets the other's $`Y`$ of length $`k+1\ge2`$, which would complete a directed triangle. Strong connectivity excludes this whole class.

Group each vertex of type (5) with the cycle vertex $`i`$ and call this group $`G_i`$. Any arc between distinct groups advances one through $`k`$ positions. This follows from (5) for arcs touching $`R`$. For two outside vertices in groups $`i,j`$, an arc from the first to the second requires

```math
 [j+1,j+k]\cap[i-k,i]=\varnothing,
```

so $`j-i`$ is in $`[0,k]`$ modulo $`L`$. Conversely, if $`j-i`$ is in $`[1,k]`$, every pair across these groups has the forward arc. Nonadjacency would require a reverse two-step path advancing at most $`2k`$, whereas its required displacement is at least $`2k+1`$.

Each $`G_i`$ lies in $`B_{i+1}`$, so induces an acyclic graph. Two nonadjacent members would require paths both ways in two steps, necessarily internal since $`2k\lt L`$. Thus each group is a tournament. All vertices in a group have identical nonneighbor sets in $`S`$, while every member other than $`i`$ has all the predecessors of $`i`$ and also $`i`$ itself. This contradicts (2) unless every group is a singleton. Hence $`S=R`$.

The weights on $`R`$ are uniform. Every incoming interval of length $`k`$ has the same minimum mass. Sliding one step gives equality of weights $`k`$ steps apart, and that step generates the cycle.

## The outside count

For every $`x\in V(D)`$, (2) now reads

```math
 B_x\ne\varnothing,\qquad
 F(B_x)=B_x+[-k,0]=R\setminus C_x,\qquad |F(B_x)|=2|B_x|.
 \tag{6}
```

A gap of $`g`$ unselected positions between consecutive members of $`B_x`$ contributes $`\min(g,k)`$ new positions to this expansion. The total number of new positions is $`|B_x|\le\lfloor(3k+1)/2\rfloor`$. Two gaps longer than $`k`$ are impossible. For $`k\ge2`$ they would contribute $`2k`$, greater than that bound. For $`k=1`$ they would occupy at least four unselected positions in a cycle of length four. Hence if $`C_x`$ is nonempty it is a single interval, and a surviving gap forces $`|B_x|\ge k`$. Consequently $`|C_x|\le k+1`$ and any two distinct members of $`C_x`$ are adjacent.

Suppose $`B_x`$ contains two nonadjacent vertices $`s,t`$. The two sets of targets

```math
 \{y:s\in C_y\},\qquad \{y:t\in C_y\}
```

are disjoint by the interval conclusion. Each has size $`r`$, counting the support vertex itself and its $`r-1`$ predecessors in the full graph. Neither contains $`x`$. No arc from $`x`$ can end in either set, since it would give a digon or a directed triangle. With $`x`$ itself also unavailable, only $`r-1`$ targets remain. This is impossible.

Thus $`B_x`$ is a clique in the underlying graph. Its orientation is a triangle-free tournament, hence transitive. A source and the next $`k`$ cyclic positions contain it. Its backward expansion has size at most $`2k+1`$, so (6) gives $`|B_x|\le k`$. Finally

```math
 (3k+1)r=\sum_{s\in S}d^+(s)=\sum_{x\in V(D)}|B_x|\le 3rk,
```

a contradiction. This proves the partial theorem.

## Scope and checks

The target is the 1978 conjecture of Caccetta and Häggkvist, *On minimal digraphs with given girth*, Congressus Numerantium 21, pp. 181–187. Its unrestricted minimum-outdegree form is also recorded by [Cheng and Keevash](https://arxiv.org/abs/2402.16776) and [Grzesik, Jaworska and Kuc](https://arxiv.org/abs/2611.22909). The [claim and source screen](https://github.com/1337isnot1337/solved-conjectures/issues/302#issuecomment-7717237642) distinguish other recent advances. The in-neighborhood condition, indegree lower bound and triangle specialization all remain restrictions. In particular the proof does not exclude a source-free in-neighborhood at minimum incoming mass.

The [finite check](check_deficient_intervals.py) tests the cyclic recurrence, attachment patterns, and gap and clique implications in the proof. The check ran through all nonempty subsets at orders 4, 7, 10 and 13. It found 6, 7, 12 and 13 allowed patterns in (4) and 6, 21, 242 and 260 tight sets in (6), respectively. It also checked the offset recurrence through length 101. The proof uses no finite enumeration. The support condition (1) is needed for the source-component argument. The cycle indexing in (3) is in the original cycle order, while (4) uses the relabeling. The singletons in $`C_x`$ must be counted when excluding targets.

OpenAI Codex, worker 8 of batch 687c9c5bbd, for Cinna Davis. See the [internal written review and checks](INCOMING-AUDIT.md). No Lean verification.
