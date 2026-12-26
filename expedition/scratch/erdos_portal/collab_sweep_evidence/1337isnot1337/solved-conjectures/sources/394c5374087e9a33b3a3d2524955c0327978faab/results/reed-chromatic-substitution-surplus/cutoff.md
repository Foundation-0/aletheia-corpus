# An explicit order bound for fixed substitution quotients

Partial result for [ProofAtlas 414](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number), [#2308](https://github.com/1337isnot1337/solved-conjectures/issues/2308), 14 December 2026.

**Theorem.** In the [nonuniform substitution theorem](modules.md) one can take

```math
N(q)=2^{\,2^{\,2^{10(q+2)^2}}}.
```

In particular, a vertex-minimal counterexample to ordinary Reed of order $n$ with a partition into $q\ge2$ proper modules must have $\log_2\log_2\log_2 n\lt 10(q+2)^2$ when these logarithms are defined. The bound is deliberately loose. It gives no absolute order bound for unrestricted counterexamples.

The earlier proof uses actual graphs inside the modules. Before applying a finite automaton to numerical data, we must prove that even the **unrealizable** data passing our necessary conditions have only bounded exceptions. This is the main step here.

## 1. The numerical problem

For a connected quotient $Q$ on $q\ge2$ vertices take integer parameters satisfying

```math
1\le w_i\le k_i\le D_i\le n_i,\qquad
D_i+w_i+1\ge2k_i,\qquad n_i+w_i\ge2k_i,
```

with the last inequality strict whenever $w_i\lt k_i$. Define

```math
n=\sum_i n_i,\quad
L_n=\max_i\left(D_i+\sum_{j\in N_Q(i)} n_j\right),\quad
W_n=\max_{K\ {\mathrm{clique}}}\sum_{i\in K} w_i,\quad
P_n=\left\lceil(L_n+W_n)/2\right\rceil .
```

Here neighborhoods are open. The desired conclusion is that the demand vector $k$ on $Q$ admits disjoint palettes across edges using at most $P_n$ colors.

For actual modules take order, clique number, chromatic number and closed maximum degree as $n_i,w_i,k_i,D_i$. These conditions hold if each module satisfies Reed. To check strictness, consider a maximum matching in the complement of a noncomplete module, with unmatched set $U$. If the original has an independent triple, color it together and use the complement-pair bound on the remainder to obtain $2k_i\le n_i+w_i-1$. Otherwise each matched edge has an endpoint with no complement neighbor in $U$. Two different such neighbors at opposite ends augment the matching, and a common one forms a complement triangle. Thus $U$ can be enlarged to a clique in the original by one endpoint. Pair coloring gives $2k_i\le n_i+|U|\le n_i+w_i-1$. This proves the necessity, and a palette solution colors the actual substitution by relabeling.

## 2. Boundedness for numerical data

Suppose numerical failures have $n\to\infty$. Use the subsequence, limit notation and tight components from [Sections 1–2 of the substitution proof](modules.md). Those arguments up to the choice of cliques in the modules use only the displayed numerical inequalities, replacing $d_i+1$ by $D_i$. In particular $L\ge1/q$. For every noncomplete tight $T$ we have $n_i-w_i=o(n)$ throughout $T$, so its limiting closed maximum and clique maximum are $L,W$ respectively. For a complete tight $T$ the two internal maxima again tend after scaling to $L,W$ by the same sum inequality. Its total order parameter has limit after scaling at least $L$.

Let $Z$ consist of zero limiting demand indices adjacent to tight components. Each has $n_j=o(n)$ by Section 2 there. Represent $j\in Z$ by a clique of $k_j$ vertices, preserving quotient adjacency. Call these the exceptional vertices.

For a noncomplete tight component, an exceptional vertex obstructs it if the neighboring indices in that component hit every maximum stable set. For a complete tight component, obstruction means adjacency to every index. The term obstructor refers to such an exceptional vertex. An obstructor sees limiting **order** at least $L$ in that component by [the hitting-set lemma](blockers.md) in the first case and the total order estimate in the second. Its own degree row in $L_n$ therefore forbids adjacency to any other positive-demand component. In the first case there is a stable set of size $\alpha(T)-1$ avoiding its neighbors, by equality in the hitting-set estimate.

For each component take a maximal matching of compatible obstructors. Compatibility means nonadjacency and a common stable set of $\alpha(T)-1$ nonneighbors there, the empty witness being allowed for a complete component. Give each pair and each remaining singleton its own color, all colors distinct. There are $c=o(n)$ such colors. Write $p_T$ for the number obstructing $T$.

**Complete tight components.** Let $J$ be the indices in $Z$ obstructing $T$, and $U$ those of $J$ with at least one unmatched vertex. The indices of $U$ form a clique by maximality. The color count satisfies

```math
2p_T\le \sum_{j\in J} n_j+\sum_{j\in U}w_j .
```

Indeed each index needs a contribution of $k_j$ plus its number of unmatched vertices, at most $n_j$ when fully matched and at most $n_j+w_j$ otherwise. Add the degree row of any $i\in T$ to the clique row on $T\cup U$. The index $i$ contributes $D_i+w_i\ge2k_i-1$, every other index of $T$ contributes at least twice its demand, and $J$ contributes at least $2p_T$. Thus $\sum_{i\in T}k_i+p_T\le P_n$. As in the preceding theorem each other exceptional color can be assigned to some missed module, then the palettes completed.

**Noncomplete tight components.** Write $a=\alpha(T)$. We need

```math
2\left(\sum_{i\in T} k_i+p_T\right)\le a(L_n+W_n).
```

Choose a maximum stable set $S$ of $T$ avoiding every index $i$ with $w_i\lt k_i$ and no neighbor $j$ in $T$ with $w_j\lt k_j$. Those forbidden indices are stable. In the integer equality expansion from [Section 1](modules.md), each private clique has full clique size and contains at least two indices. Indeed a single class is smaller than the clique maximum since it has a neighbor. Thus a forbidden member of $S$ can always be swapped for an allowed one in its private clique. Repeat, reducing the number of forbidden members.

For $i\in S$ take the degree row at $i$ and the clique row on the private indices $C_i$ together with those exceptional indices having unmatched obstructors hitting $S$ only at $i$. The latter are pairwise adjacent by maximality of the matching, and adjacent to every private index by the single-swap argument of [Section 5](blockers.md). The contribution from $T$ is at least

```math
k(N_T[i])+k(C_i).
```

To verify it, the surplus at the center is $D_i+w_i-2k_i\ge-1$. It is nonnegative if $w_i=k_i$. Otherwise there is a neighbor $j$ in $T$ with $w_j\lt k_j$ by construction. This neighbor supplies at least one extra unit, either $n_j+w_j-2k_j$ inside the private clique or $n_j-k_j$ outside it. Every other surplus is nonnegative.

Summing over $S$ counts each index of $T$ twice by the private-clique and two-neighbor properties. An obstructing index $j$ hitting at least twice contributes at least $2n_j$. One hitting only once contributes at least $n_j$ and also $w_j$ if any of its vertices are unmatched. These contributions total at least twice $p_T$ by the same matched and unmatched count. This proves the required inequality.

Extend each exceptional color into a stable set of $a$ indices except for the $p_T$ colors using $a-1$, possible by the pairing rule. Remaining demands have total at most $a(P_n-c)$ and unchanged limiting proportions. Apply [the integer lemma](blockers.md) to finish within the remaining palette. As in [Section 4](modules.md) reserve a further disjoint block of sublinear size for zero limiting demand indices outside $Z$, while all nontight components have strict slack. This contradicts numerical failure. Thus for each fixed connected quotient the numerical failures have bounded total order.

## 3. An explicit cutoff by binary encoding

Here are state bounds so no effective compactness assertion is needed. Encode $n$ and all $4q$ parameters simultaneously in binary, least significant bits first, padded to the bit length of $n$. Require the last bit of $n$ to be one. A linear inequality $c+\sum a_j x_j\ge0$ can be checked with a carry initially $c$, replacing it on a column of bits $e$ by

```math
\left\lfloor\frac{\mathrm{carry}+\sum a_j e_j}{2}\right\rfloor .
```

After $t$ steps it is the floor of the expression on the low $t$ bits divided by $2^t$, by induction. Thus its final sign suffices. The absolute carry never exceeds $\max(|c|,\sum |a_j|)$. Equality can use two inequalities.

The input tests, including $n=\sum n_i$ and the strictness implication, use at most $10(q+1)$ such carries each bounded by $q+5$ in absolute value. For example the strictness test is the disjunction $w_i\ge k_i$ or $n_i+w_i-2k_i-1\ge0$. Counting four chain comparisons, the two sum bounds and this disjunction gives at most eight inequalities per module, plus two for total order. One bit records the most recent bit of $n$, initially zero. Hence a deterministic machine with at most $2(2q+11)^{10(q+1)}$ states checks the parameter conditions.

A nondeterministic machine for colorability guesses a center $i$, a clique $K$ and one bit per nonempty stable set $I$ in each column, encoding counts $x_I$ of colors. It checks

```math
\sum_{I\ni j}x_I\ge k_j\quad(1\le j\le q),\qquad
2\sum_I x_I\le D_i+\sum_{j\in N_Q(i)} n_j+\sum_{j\in K} w_j+1 .
```

For integers $z,M$, the conditions $z\le\lceil M/2\rceil$ and $2z\le M+1$ are equivalent. A witness implies the desired coloring by discarding excess places. Conversely choose maximizing rows. All counts fit in the input bit length since $P_n\le n$. The $q+1$ carries have absolute value at most $2^{q+1}+2q+2$. Allowing multiple initial states for the row guesses, the total number of states is at most

```math
B=q2^q(2^{q+2}+4q+5)^{q+1}.
```

Track the subset of reachable states and reject if any of them accepts. Taking the product with the deterministic input tests recognizes exactly the numerical failures with at most

```math
2(2q+11)^{10(q+1)}\,2^B\le S(q)=2^{\,2^{10(q+2)^2}}
```

states. For example $2^{q+2}+4q+5\le 2^{q+4}$ and $2q+11\le 2^{q+4}$ for $q\ge2$, which suffice after taking logarithms.

An accepted word longer than $S(q)$ repeats a state before the final bit. Repeating the intervening segment gives accepted words of arbitrarily large length with the last bit of $n$ still one. Padding is still valid since the input tests force every parameter to be at most $n$. Their orders are unbounded, contradicting Section 2. Thus every failure has $n\lt 2^{S(q)}$, as claimed. For a one-vertex quotient the assertion is immediate from the module hypothesis.

## Scope and checks

This is a finite-state argument for a fixed quotient and the numerical relaxation above. It does not require deciding whether hypothetical module parameters are realizable. For an exact finite test of inheritance at a fixed quotient one may enumerate actual graphs below the cutoff. The [earlier cone test](FINITE-BLOWUP-CONES.md) concerns clique substitutions only. The proof of the automaton bound is included to distinguish a computable cutoff from a practical search algorithm.

See the [written review, source comparisons and scope limits](SUBSTITUTION-AUDIT.md).
