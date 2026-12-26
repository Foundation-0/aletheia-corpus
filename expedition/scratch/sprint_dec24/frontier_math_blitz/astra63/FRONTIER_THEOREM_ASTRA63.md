# Three is the sharp threshold for Taletskii’s domination inequality

For every finite simple graph of average degree at most three, the number of 3-dominating sets is at most the number of independent sets. **Equality holds exactly for cubic graphs.** The argument also works when the requirement varies from vertex to vertex.

## 1. The question and the result

Write $d(v)$ for the degree in $G=(V,E)$ and $i(G)$ for the number of independent vertex sets, including the empty set. Given demands $r:V\to\mathbb N$, let $D_r(G)$ count all $D\subseteq V$ such that each $v\notin D$ has at least $r(v)$ neighbors in $D$. Vertices in $D$ carry no condition. For constant demand $k$ write $D_k(G)$.

Taletskii asked whether $2|E|\le k|V|$ implies $D_k(G)\le i(G)$ with equality precisely for $k$-regular graphs. See [Conjecture 1, §4](https://arxiv.org/pdf/2305.01577#page=14) and [the Proposition on p. 1628](https://doi.org/10.4213/sm9870e). Taletskii proved the cases $1,2$. [Jalil’s construction](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples/blob/056fd038ff0b2712f703b5aaf914482f72ce6cad/PROOF.md) gives strict failures for every $k\ge4$. This leaves the positive case $3$.

**Theorem.** Put $t=11/9$. For $0\le r(v)\le3$ at every vertex, with no assumption on the average degree,

$$
  \boxed{\quad t^{\sum_v r(v)}D_r(G)\ \le\ t^{2|E|}i(G).\quad} \tag{1}
$$

The inequality is strict if some $d(v)<r(v)$. In particular, if $2|E|\le\sum_v r(v)$ then

$$
  D_r(G)\le i(G), \qquad D_r(G)=i(G)\quad\Longleftrightarrow\quad
  d(v)=r(v)\ \text{for every }v. \tag{2}
$$

Thus for positive integers $k$, Taletskii’s assertion holds for **all** graphs exactly when $k\le3$. The greatest allowed upper bound on varying demands in (2) is also three. The constant $11/9$ certifies the estimates below. No claim of optimality for this auxiliary constant is needed.

## 2. Why a local degree allowance appears

For $X=V\setminus D$ the constraint at $v\in X$ is exactly
$$
   d_{G[X]}(v)\le d(v)-r(v).
$$
Set $H=\{v:d(v)\ge r(v)\}$ and $L=V\setminus H$. Thus $X\subseteq H$. Give each $v\in H$ its original allowance $c_v=d(v)-r(v)$. These integers stay fixed when vertices are deleted.

For an induced graph $J$, let $F(J)$ count subsets $X$ of its vertices with $d_{J[X]}(v)\le c_v$ for all $v\in X$. Write $C(J)=\sum_{v\in V(J)}c_v$. With this notation $D_r(G)=F(G[H])$.

**Weighted counting lemma.** If $c_v\ge0$ is integral and $d_J(v)\le c_v+3$ at each vertex, then
$$
     F(J)\le t^{C(J)} i(J). \tag{3}
$$

We prove this lemma for arbitrary allowances. A neighbor of a deleted vertex keeps its allowance. The hypothesis therefore passes to every induced graph.

## 3. A lower bound for independent sets

For a graph $J$ on $n$ vertices put $s=\sum_v d_J(v)=2|E(J)|$. We first show
$$
  i(J)\ge a^n b^s,\qquad a=\frac{153}{100},\qquad b=\frac{487}{500}. \tag{4}
$$

For the graph on zero vertices both sides equal one. Choose a minimum-degree vertex $x$ of degree $d$ and set $R=J-N[x]$, where $N[x]$ is $x$ together with its neighbors. Independent sets omitting or containing $x$ give $i(J)=i(J-x)+i(R)$. Deleting $x$ reduces $s$ by $2d$. Deleting $N[x]$ reduces it by at least $d(d+1)$, since each deleted vertex had degree at least $d$ and surviving degrees cannot increase. By induction, since $0<b<1$, division by $a^n b^s$ gives a lower bound of
$$
  \frac{1}{a b^{2d}}+\frac{1}{a^{d+1}b^{d(d+1)}}. \tag{5}
$$
This is greater than one. For $d\ge9$ the first term alone suffices since $a b^{18}<1$. For $0\le d\le8$ the following integers are the floors of $1000$ times (5), obtained by integer division after substituting the two fractions.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Floor | 1307 | 1139 | 1053 | 1015 | 1008 | 1022 | 1050 | 1090 | 1141 |

Suppose every allowance is at least two. Then $C=C(J)\ge2n$ and $s\le C+3n$. Since $tb>1$ and $a b^5 t^2>2$, (4) gives
$$
 t^C i(J)\ge (tb)^C a^n b^{3n}\ge (a b^5 t^2)^n \ge 2^n \ge F(J).
$$
This proves (3) in that case, including $n=0$.

## 4. Counting at a vertex of small allowance

Proceed by strong induction on $n$. If $x$ has allowance zero, a counted subset containing $x$ must avoid all its neighbors. Set $R=J-N[x]$. Hence $F(J)\le F(J-x)+F(R)$. Both smaller weights are at most $t^{C(J)}$, so the independent-set recurrence proves (3).

We may now assume all allowances positive and at least one equal to one. Choose $x$ of **minimum current degree among the vertices with allowance one**. Write $d=d_J(x)\le4$, $N=N(x)$, $R=J-N[x]$. Partition $N$ into $U$ of allowance one and $B$ of allowance at least two. Write $h=|B|$. For $u\in N$ let $R_u=R-N(u)$ and put
$$
 A=i(J-x),\qquad I=i(R),\qquad I_u=i(R_u).
$$
Then $0\le I_u\le I$ and
$$
 i(J)=A+I,\qquad A\ge I+\sum_{u\in N} I_u. \tag{6}
$$
The lower bound counts independent sets in $J-x$ meeting $N$ in zero or one vertex. All these cases are disjoint.

A subset counted by $F(J)$ that contains $x$ contains at most one neighbor. With no neighbor its remainder belongs to the family on $R$. If the neighbor is $u\in U$, then $x$ has used the entire allowance at $u$, forcing the remainder into $R_u$. If $u\in B$, we may simply bound the number of remainders by $F(R)$. Consequently
$$
 F(J)\le F(J-x)+(1+h)F(R)+\sum_{u\in U}F(R_u). \tag{7}
$$

Let $W=t^{C(J)-1}$, $p=t-1$ and $q=\max\{p,t^{-(d+h)}\}$. Removing $N$ costs at least $d+h$ units of allowance. If $R_u\ne R$, deleting the additional vertices costs at least one more. Let $e_u=1$ in this case and $0$ otherwise. By induction,
$$
 \frac{F(J)}{W}\le A+(1+h)q I +\sum_{u\in U}q t^{-e_u}I_u.
$$
Our target is $t(A+I)$. Subtract $A$ from both sides. By (6), $pA\ge pI+p\sum_{u\in U}I_u$. Thus it suffices that
$$
 (1+h)q I +\sum_{u\in U}(q t^{-e_u}-p) I_u\le(t+p) I. \tag{8}
$$

### The two cases where a further deletion matters

First bound each summand on the left of (8) by $(q-p)I$. This works for all pairs $(d,h)$ except $(2,0)$ and $(3,0)$. In either exceptional case, if some edge leaves $N[x]$, its endpoint $u\in N$ has allowance one and $e_u=1$. Since $q/t>p$ in these two cases, this one summand is at most $(q/t-p)I$.

For clarity the whole scalar check is given here. Take $g=q-q/t$ for $(d,h)=(2,0),(3,0)$ when an edge leaves, and $g=0$ for every other pair. The closed exceptional neighborhoods are treated separately below. For each row, substituting the integers $h=0,\ldots,d$ in
$$
 M(d,h)=t+p-(1+h)q-(d-h)(q-p)+g
$$
gives the indicated minimum. Thus (8) follows by multiplication by $I$.

| $d$ | Minimum of $M(d,h)$ |
|---|---|
| 0 | $4/9$ |
| 1 | $1/33$ |
| 2 | $28/11979$ |
| 3 | $2617/131769$ |
| 4 | $4072/43923$ |

As a reproducible arithmetic recipe, start with $q=(9/11)^{d+h}$, replace it by $2/9$ if smaller, and in the two exceptional entries add $2q/11$ to the uncorrected margin. The Lean lemma `rate` checks the fifteen pairs by kernel reduction. The independent oracle maximizes each uncollected linear expression at the endpoints $I_u/I\in\{0,1\}$, using the original factor $t^{-(d+h)}$.

### Closed exceptional neighborhoods

Now $d\in\{2,3\}$, $h=0$ and no edge leaves $N[x]$. All $d+1$ vertices there have allowance one, so by the minimum-degree choice each has at least $d$ neighbors. All those neighbors are inside $N[x]$. The component is therefore $K_{d+1}$.

In an $m$-clique with allowance one, precisely the subsets of size at most two are admissible, and independent subsets have size at most one. The ratios are $7/4<t^3$ for $m=3$ and $11/5<t^4$ for $m=4$. Counts multiply over disjoint components because choices on different components are independent. Apply the induction hypothesis to $R$. This completes the proof of (3).

## 5. Restoring the vertices forced into the dominating set

On $G[H]$ the hypothesis of (3) holds since $d_{G[H]}(v)\le d(v)=c_v+r(v)\le c_v+3$. Define the total excess $P=\sum_{v\in H}(d(v)-r(v))$ and deficit $Q=\sum_{v\in L}(r(v)-d(v))$. We have
$$
 D_r(G)\le t^P i(G[H]).
$$

Add the vertices of $L$ back in any order. If the current graph is $J$ and the next vertex $v$ has original degree $j$, at most $j$ neighbors are already present. Deleting those neighbors from each independent set of $J$ gives a map to the independent sets avoiding them. Every image has at most $2^j$ preimages, since only the choices on those neighbors can vary. The new independent sets containing $v$ therefore number at least $2^{-j}i(J)$. The multiplicative increase is at least $1+2^{-j}$.

Every such $j$ is at most two, and the exact comparisons are
$$
 2>t^3,\qquad 3/2>t^2,\qquad 5/4>t.
$$
In particular each increase is strictly greater than $t^{r(v)-j}$. This proves $i(G)\ge t^Q i(G[H])$, strictly when $L\ne\varnothing$. As $P-Q=2|E|-\sum_v r(v)$, (1) follows.

If the total demand is at least $2|E|$, (1) gives $D_r(G)\le i(G)$. If some degree differs from its demand, the sum condition forces $d(v)<r(v)$ at some vertex, giving strictness. When every degree equals its demand, taking the complement is a bijection between the counted subsets and independent sets. This proves the full equality assertion, including the empty graph.

## 6. Exact sharpness and minimal failures

### Uniform demands

For $k\ge4$, use [Jalil’s](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) $K_{k+2}\sqcup K_2$. Its degree sum is $(k+2)(k+1)+2=k(k+4)+4-k$. The two vertices of the smaller clique must be in every $k$-dominating set. In the other clique one can omit up to two vertices, whereas an independent set takes at most one vertex in each clique. Hence
$$
 D_k=k+3+\binom{k+2}{2},\qquad i=3(k+3),\qquad
 D_k-i=\frac{k^2-k-10}{2}>0.
$$
At $k=4$ the degree sum is exactly $32$ and the two counts are $22$ and $21$. This proves failure at the first excluded integer, without a search. Disjoint unions of $m$ such eight-vertex examples have ratio $(22/21)^m$ at average degree exactly four.

Even the mean-degree ceiling at the positive integers $1,2,3$ cannot be increased by any fixed $\varepsilon>0$. Take one $K_{k+2}$ and $m$ copies of $K_{k+1}$. The latter have ratio one. The first has the same extra $\binom{k+2}{2}$ choices as above compared with its independent count. The mean degree is $k+(k+2)/(k+2+m(k+1))$, tending to $k$ from above.

### Smallest graph orders

The separate exhaustive check described in §7 gives the following additional minimality statements. For uniform positive $k$ there is no failure on fewer than eight vertices. Up to isomorphism the only failures on eight vertices are

| $k$ | Graph | Degree sum | $D_k$ | $i$ |
|---|---|---|---|---|
| 4 | $K_6\sqcup K_2$ | 32 | 22 | 21 |
| 5 | $(K_7-e)\sqcup K_1$ | 40 | 19 | 18 |

For the second row the isolate is forced. Inside the seven-vertex component one can omit nothing, any singleton, the two endpoints of the missing edge together, or two of the five universal vertices. This gives $1+7+1+10=19$. Its independent sets consist of the empty set, seven singletons and the missing edge pair. The isolate doubles this count.

For varying demands bounded by four, the first erroneous equality occurs on three vertices. Give $K_3$ demands $(1,1,4)$. The third vertex is forced and suffices to dominate either of the others. Both counts are four. The first strict reversal occurs on five vertices. Give the vertices of $K_4$ demand two and an additional isolate demand four. The demand sum and degree sum both equal twelve. The isolate is forced and at least two clique vertices must be chosen, giving $11$ choices against $10$ independent sets. Both examples have positive demands. The minimal-order check also allows zeros.

## 7. Independent finite verification

The universal theorem uses only the preceding induction and rational inequalities. The finite census in `verify_theorem_oracle.py` proves the supplementary minimal-order statements and exercises the bounds. It has no input files or imports from the Lean development.

1. For each $n$, list all nonincreasing degree sequences in $[0,n-1]^n$ of even sum. Fill the symmetric adjacency matrix one upper-triangular row at a time. A row must have its prescribed number of remaining ones. A future vertex with a negative remaining degree or more required neighbors than available cannot be completed.
2. Within each group of future vertices having the same target degree and the same adjacency to all processed rows, place neighbors of the current vertex first. To see completeness, take any completion, permute within these groups to put its neighbors first, and carry the permutation through the unprocessed submatrix. This preserves every processed entry and degree. Iteration shows that every isomorphism class occurs. Duplicates are harmless.
3. For each graph and each labelled subset $D$, count edges from every outside vertex to $D$. Their minimum, taken as $n$ for $D=V$, contributes to all uniform $k$ up to that minimum. For $k>n$ only $V$ works and $i(G)>1$ when $n>0$. Independently test whether $D$ contains an edge. Check the implication and equality criterion for every $0\le k\le n$. The empty graph always satisfies both.
4. For $n\le5$, record the vector whose coordinate at $v$ is four for $v\in D$ and otherwise the number of neighbors in $D$ capped at four. A subset satisfies exactly the demand vectors coordinatewise below this vector. Successive suffix sums along each coordinate count all $5^n$ demand vectors. These tests include the quantitative estimate for every vector bounded by three.
5. The numbers of completed matrices, with repetitions, are $1,2,4,11,40,236,2307,39331$ at orders one through eight. There are exactly two uniform reversals among these labelled outputs and zero erroneous uniform equalities. The degree-one vertices in the first reversal are adjacent. In the second the isolate and five vertices of degree six force the displayed graph. The degree sequences differ, so the two failures exhaust the isomorphism types.

The script also checks the rational bounds in (4)–(8), the restoration costs and the explicit examples. For the infinite family it tests $4\le k\le12$ directly. The general argument is the identity in §6, formalized for every $k\ge4$.

## 8. SOP-27 Why-Peel

**T1. Separate the graph constraint from the proof constant.** A maximum-degree bound of three would immediately force the complement of a 3-dominating set to be independent. Average degree three permits adjacent vertices with positive allowance. In $K_5\sqcup 2K_1$, the average degree is $20/7$. Omitting an adjacent pair of clique vertices works. The complement map alone therefore cannot prove the desired count. The counts here are $16$ and $24$.

**T2. Change the representation.** An outside vertex needs enough neighbors in $D$. Measuring its neighbors inside $X$ instead turns the condition into an upper bound, inherited by every subset. Fixing these allowances before deletion makes (7) legitimate. For example, in $K_5$ at demand three a pair may be omitted. Deleting a third vertex and recomputing the allowances on the remaining $K_4$ would reduce them from one to zero and incorrectly forbid that pair.

**T3. Reverse the count.** Ask how many independent sets have to appear when a deficient vertex returns. Even with all possible neighbor choices lost, a vertex of degree $j$ gives the factor $1+2^{-j}$. Thus a single exchange rate must fit below $2^{1/3},\sqrt{3/2},5/4$. The $K_5$ example with unit allowances forces $t^5\ge16/6$ in (3). The chosen $11/9$ fits between these necessary lower and sufficient upper tests. The proof of (3) is the part that makes this rate work on arbitrary graphs.

**T4. Locate the obstruction.** Without the extra deletion the scalar margins at $(2,0)$ and $(3,0)$ are $-130/1089$ and $-955/11979$. One edge leaving the neighborhood repairs each deficit. When there is no such edge, the minimizing pivot forces a clique, already counted exactly. At demand four, the two degree-one vertices in $K_2$ supply only three independent choices in exchange for six deficit units. The six surplus units in $K_6$ yield the ratio $22/7>3$. No common rate can satisfy both $t^6\le3$ and $t^6\ge22/7$. The graph itself violates the conclusion, which certifies that the obstruction persists under any method.

## 9. Formal scope

The standalone [Lean source](FrontierTheoremAstra63.lean) uses `SimpleGraph V` restricted to any finite set of vertices `S`. The degree sum avoids division and agrees with twice the number of edges. The neighborhood operation always filters by adjacency in the specified set.

| Result | Declaration in `Astra63` |
|---|---|
| Weighted counting lemma | `high` |
| Exponential estimate and strict deficit | `demand_bound` |
| Variable demands and equality | `demand_comparison` |
| Uniform conjecture through three | `taletskii_le_three` |
| Prior negative family, proved for all $k\ge4$ | `twoCliques_counterexample` |
| Universal cutoffs in both directions | `taletskii_threshold`, `varying_threshold` |
| Additional concrete witnesses | `order_eight_five`, `unequal_tie`, `varying_reversal` |

The complete threshold theorems and equality result are kernel proofs independent of the Python enumeration. The small-order exclusion census and the disjoint-union corollaries are supplementary results in this note. The former uses the exact oracle. No claim of a Lean replay of the census is made.
