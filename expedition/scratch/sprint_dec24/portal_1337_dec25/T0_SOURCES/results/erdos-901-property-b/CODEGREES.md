# Large sets on which every small subset has high codegree

[Problem and earlier restrictions](README.md) · [Finite checks](check_codegrees.py) ·
[Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Partial theorem for [Erdős 901](https://www.erdosproblems.com/901), 12 December 2026.**
Write $`d_J(T)`$ for the number of edges of a family $J$ containing $T$.
Suppose a finite $n$-uniform family $H$ has no proper two-coloring and
$`|H|\le 2^n n^\alpha`$ for some fixed $`\alpha\ge0`$.
Fix $`0\lt\beta\lt1`$ and put $`a=1/(2-\beta)`$.
For all sufficiently large $n$ there is a subfamily $J$ with

```math
 |J|\ge \frac{2^n}{1024 n^a}
```

such that **every** $`e\in J`$ has a subset $S_e$ of size
$`\lfloor\beta n\rfloor`$ with the following property. For any fixed
$`c>0`$, put $`t=\lfloor cn/\log_2 n\rfloor`$. Then

```math
 d_J(T)\ge 2^{(1-\beta-c(\alpha+a)-o(1))n}
 \qquad (T\subseteq S_e,\ |T|=t).
```

The leading exponent is positive for $`c\lt(1-\beta)/(\alpha+a)`$.
The same family and sets work at all these scales. In particular
there are two different edges meeting in at least

```math
 \left(\frac{1}{\alpha+1/2}-o(1)\right)\frac{n}{\log_2 n}
```

vertices. Indeed any fixed smaller positive coefficient can be used
as $c$ with a sufficiently small fixed $\beta$.

The [earlier neighborhood result](https://github.com/1337isnot1337/solved-conjectures/blob/ceab9041f96d1ce25b7a5de2c4657a323e0d5bd6/research/erdos-901-property-b/CONTACTS.md) asks for disjoint
contacts with a center and controls intersections among its neighbors.
Here the intersections are much larger, and the conclusion about all
subsets holds internally after passing to a subfamily. There is no
prescribed singleton contact with a separate center.

## A finite form with ordered prefixes

Write

```math
 k=\lfloor\beta n\rfloor,\qquad R=2|H|2^{-n},\qquad
 \tau=\frac{n^{-a}}{128\sqrt{\log n}},\qquad
 N=n+\left\lceil\frac{8 k R}{\tau}\right\rceil .
```

Here $\log$ without a subscript is natural. We prove the size assertion
for $J$ together with the following stronger conclusion. Each $`e\in J`$
has a list of $k$ distinct vertices of $e$. For every $`1\le t\le j\le k`$
and every $t$-set $T$ among the first $j$ vertices,

```math
 d_J(T)\ge L_{j,t},\qquad
 L_{j,t}=\frac{2^{n-j}}{n^5\binom Nt}.                         \tag{1}
```

For the asymptotic statement use $j=k$ and
$`\log_2\binom Nt\le t\log_2(\mathrm e N/t)\le c(\alpha+a)n+o(n)`$.
The proof of (1) does not require a polynomial bound on $R$.

## 1. Deleting edges and recording witnesses

Start with $H$. Delete one edge whenever it has no list satisfying (1)
with degrees taken just before this deletion. Stop when this is
impossible and call the remaining family $J$.

For fixed $j$ and a fixed $t$-set $T$, let $B_{j,T}$ consist of the
deleted edges containing $T$ for which the degree of $T$ was below
$L_{j,t}$ when they were deleted. Then

```math
 |B_{j,T}|\lt L_{j,t}.
```

If this set is nonempty, the first deletion in it sees every member
still in the family. All these sets are defined before coloring. For
each deleted edge, **any** ordered list of $k$ of its vertices has
some $j,t,T$ as in (1) with the edge in $B_{j,T}$.

## 2. A bounded adaptive exposure

Use [the two signed copies per edge](https://github.com/1337isnot1337/solved-conjectures/blob/ceab9041f96d1ce25b7a5de2c4657a323e0d5bd6/research/erdos-901-property-b/PROOF.md#1-adaptive-restriction).
A copy $`i=(e,\sigma)`$ forbids constant color $\sigma$ on $e$. Take
independent fair signs on all vertices, revealing them one at a time.
Write $F_i$ for the prohibited event in this underlying assignment.
At any stage with unexposed part $U_i$, write

```math
 w_i=\Pr(F_i\mid\text{history})
     =\mathbf 1_{\{\text{exposed colors on }e\text{ agree with }\sigma\}}
       2^{-|U_i|}.
```

Call a copy long if fewer than $k$ of its vertices have been exposed.
Its contribution to the load at each of its unexposed vertices is
$w_i$. Other copies contribute zero to these loads. Reveal a vertex
with load greater than $\tau$, using a fixed tie rule, until none
exists or $N$ vertices have been revealed. Call the final weights
$`w_i^*`$.

The expected sum of the loads charged at the chosen vertices is at
most $kR$. In fact the decision to charge $w_i$ is made before the
reveal. Thus in expectation we may replace each charge by
$`\mathbf 1_{F_i}`$. Each copy is charged at most $k$ times, and
$`\sum_i\Pr(F_i)=R`$. Consequently the probability of reaching the
cap is at most $`kR/(N\tau)\le1/8`$.

### Counting witnesses at the right time

For a deleted edge that becomes short, take its first $k$ exposed
vertices in exposure order. Use the witness property in Section 1,
taking $j$ to be the position of the last vertex of $T$ in this list.
This is allowed because reducing $j$ to that position only increases
$L_{j,t}$.

For fixed $j,t$, choose $t$ exposure indices among the first $N$.
When the last of these reveals occurs, let $T$ be the corresponding
vertex set. Select the copies of edges in $B_{j,T}$ with exactly $j$
vertices already exposed, including this last vertex. Their total
current weight is at most

```math
 L_{j,t} 2^{-(n-j)}=\frac{1}{n^5\binom Nt},
```

since at most one sign per such edge remains possible. Use an empty
selection if the last reveal never occurs. The selection is known
at this time. Its expected total final weight equals its expected
current weight, by conditional expectation. Summing over the
$`\binom Nt`$ index sets and fewer than $n^2$ choices of $j,t$ gives

```math
 \mathbb E\sum_{\substack{i\text{ short at the stop}\\e_i\notin J}} w_i^*
 \le n^{-3}.                                                \tag{2}
```

Every short deleted copy is covered. The fact that we count index
sets at their last reveal matters. The colors on the final exposed
set need not be independent conditional on the set.

Suppose $`|J|\lt2^n/(1024 n^a)`$. Both copies of all edges of $J$
together have expected final weight $`2|J|2^{-n}\lt1/(512 n^a)`$.
By (2) and Markov's inequality, with positive probability the cap is
not reached and

```math
 \sum_{i\text{ short}} w_i^*\le\frac{1}{128 n^a}.             \tag{3}
```

Fix such a history. The long loads are at most $\tau$ everywhere.
Discard the unseen signs. We now complete the coloring using fresh
randomness.

## 3. A central interval for the remaining constraints

Use the surviving signed copies only. Put $`r_i=|U_i|`$, so
$`w_i^*=2^{-r_i}`$. No empty copy survives by (3). Give the free
vertices independent continuous uniform ranks in $[0,1]$. Write

```math
 p=\frac{a\log n}{n},\qquad l=\frac{1-p}{2},\qquad h=\frac{1+p}{2}.
```

Assign $+$ below $l$ and $-$ above $h$. Avoid the following events.

1. A short copy has no vertex already assigned the opposite sign.
   Its probability is at most $`(1+p)^{r_i}w_i^*\le n^a w_i^*`$.
2. A long positive copy lies entirely below $l$, or a long negative
   copy entirely above $h$. For each copy the probability is
   $`(1-p)^{r_i} w_i^*\le n^{-a(1-\beta)} w_i^*`$.
3. A long positive copy $i$ and long negative copy $j$ meet in a
   unique free vertex which is last in $U_i$, first in $U_j$, and
   ranked in $[l,h]$.

A pair event in item 3 has probability

```math
 \int_l^h x^{r_i-1}(1-x)^{r_j-1}\,dx
 \le 4 p\, n^{a\beta} w_i^*w_j^* .
```

Indeed with $`z=2x-1`$ the product
$`(1+z)^{r_i-1}(1-z)^{r_j-1}`$ is bounded by
$`(1+p)^{|r_i-r_j|}\le\exp(pk)`$ after pairing the common powers.

If none occurs, each still threatened positive long copy can demand
$-$ at its last vertex, and each still threatened negative long copy
can demand $+$ at its first. Item 2 puts these requests in the central
interval. A conflict would have only one common vertex, as any other
common vertex would have to be both earlier and later. Thus item 3
rules out conflicts. Assign all remaining colors arbitrarily.

## 4. Checking the local lemma

At any free vertex the sum of probabilities of incident events of
kinds 2 and 3 is at most

```math
 \tau n^{-a(1-\beta)} + 4 p\, n^{a\beta} n\tau^2
 \le \frac{1/128+4/128^2}{n}.
```

For the pair term sum first over copies containing the vertex. Each
has opposite neighbors of total weight at most $`n\tau`$ by summing
the loads over its own vertices. The estimate uses $`a(2-\beta)=1`$
and $`\log n\ge1`$. The sum for kind 1 over the whole instance is at
most $1/128$ by (3).

Use overlapping free supports for dependency. Each event involves at
most $2n$ variables. Thus even including itself the sum of neighboring
probabilities is less than $1/4$. With local lemma parameters twice
the event probabilities, every product of complementary parameters
over neighbors is at least $1/2$. The asymmetric Lovász local lemma
gives positive probability of avoiding all events. This contradicts
the assumption on $H$, proving the size bound for $J$.

## Sources and scope

The target is the order of $m(n)$ from
[Erdős and Lovász, page 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2).
This theorem leaves the unrestricted order open. Sections 3 and 4
adapt the first/last conflict and central interval method in
[Cherkashin and Kozik](https://arxiv.org/abs/1310.1368) to variable
lengths and a separately controlled family of short copies.

[Kostochka and Kumbhat, pp. 349–350](https://kostochk.web.illinois.edu/docs/2012/rsa09k.pdf#page=3)
give size bounds for fixed intersection cap, and
[Akhmejanova and Shabanov](https://arxiv.org/abs/1909.00448) give
edge-degree bounds with a uniformity threshold depending on that cap.
The conclusion here concerns growing subsets, all prefixes and
internal degrees after deletion. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)
records the literature checks. This is an author-checked written
argument without independent review. A [Lean formalization](FORMALIZATION.md)
proves the statements on this page, the finite form for every $`n\ge512`$.


Run `python3 check_codegrees.py` for the finite diagnostics. They use
small illustrative deletion thresholds on an eight-vertex family,
check every sign assignment for three exposure rules, compare the
weight at selection to the final weight in expectation for each
index set, and evaluate 147 pair integrals by a second count. The
asymptotic claim uses the argument above.
