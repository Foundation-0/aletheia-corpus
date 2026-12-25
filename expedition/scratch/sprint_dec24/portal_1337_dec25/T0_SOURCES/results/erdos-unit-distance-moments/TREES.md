# Fewer determining points via ternary trees

[Anchor bounds](ANCHORS.md) · [The fixed integral](SINGULARITY.md) · [Scope and sources](SOURCES.md) · [Erdős #1085](https://www.erdosproblems.com/1085)

Let $F(n)$ count the maximum possible number of unordered unit pairs among $n$ distinct points in the plane. For $n\ge 8$ write

```math
 F=F(n),\quad A=\frac{n(n-1)}{F},\quad m=\lfloor n^{1/3}\rfloor,\quad
 L=\max(1,F(m)/m),\quad H(x)=1+\log\log(3+x).
```

**Theorem 5.** Take any realisation with $F-d$ unit pairs. With absolute implied constants,

1. The labelled unit graph has a set of
   $`O(A/\sqrt L+\min\{d/L,\sqrt{Ad}\})`$
   anchors. In particular the coordinates of these vertices alone determine all the others by rational operations, and the Jacobian of squared edge lengths has rank at least twice the number of nonanchors.
2. The tuple can be approximated arbitrarily closely, preserving its exact unit graph, using coordinates all in a **single** real number field of log degree
   $`O(AH(L)/\sqrt L+\min\{d/L,\sqrt{Ad}\})`$
   over $\mathbb Q$.
3. The exponent from the [fixed Gaussian integral](SINGULARITY.md) satisfies
   $3/2\le n+g(n)-F\le O(A/\sqrt L)$.

The [elementary construction](MOMENTS.md#a-scale-using-one-fixed-interaction) gives $L\gtrsim\log n$ as $n\to\infty$. Thus for extremisers all three upper bounds improve from $O(A)$ to $o(A)$. These conclusions leave the growth of $F(n)$ open. In particular they do not show that the function defined by the integral is any easier to estimate than $F(n)$.

[Theorem 6](BINARY.md) sharpens the integral estimate by keeping track of the two possible intersections of a pair of circles.

## An activation lemma

Work in a finite simple graph in which two distinct vertices have at most two common neighbours. In one round, activate every vertex with at least three already active neighbours. Active vertices stay active.

Suppose $S$ is the set of $s$ currently inactive vertices. Let $B$ consist of the vertices of $S$ with at least three neighbours outside $S$. Suppose $B\subseteq U\subseteq S$ and every vertex of $U\setminus B$ has at least $q$ neighbours in $U$, for an integer $q\ge 1$.

**Lemma.** We can activate all of $U$ in $O(H(q))$ rounds by first making $O(sq^{-3/2})$ of the vertices of $S$ active.

For bounded $q$ take all of $U$. In the rest of the proof take $q$ sufficiently large. Choose $h$ minimal with

```math
 M=3^h\ge 60\log_2 q.
```

Start with the induced graph on $U$. At each vertex of $B$ append a separate tree of height $h$ with that vertex as root and $q$ children at every level before the last. The common neighbour bound still holds. Every vertex reached in fewer than $h$ steps from a vertex of $U$ has degree at least $q$ in this augmented graph.

### Embeddings with controlled intersections

At a fixed $v\in U$ embed an ordered full ternary tree of height $h$ with root $v$, placing the children one at a time in breadth-first order. There are $M$ leaves and fewer than $2M$ vertices. For each child of an already placed parent $P$, select uniformly from a list of $b=\lfloor q/2\rfloor$ neighbours of $P$. Fix the list deterministically given the past placements, with the following exclusions.

* Exclude the vertices already used.
* For each earlier vertex $y\ne P$, exclude all its neighbours.
* For every pair of distinct earlier vertices $y,z$ and every common neighbour $w$ of theirs other than $P$, exclude all neighbours of $w$.

Inside the neighbourhood of $P$ the second rule excludes at most two candidates per earlier vertex and the third at most four per earlier pair. In total $O(M^2)<q/2$ candidates are excluded. Thus we can always take such a list.

The tree is induced. Moreover, **every** common neighbour of any three distinct vertices of the tree belongs to the tree. Indeed, when the last of the three was placed, the only possible such neighbour was its parent by the third rule.

Independently of the two embeddings and of all other seed choices, make each vertex of the augmented graph a seed with probability $p=Cq^{-3/2}$, where $C=576$. Given the seeds let $Z$ be the probability over the embedding that all the leaves are seeds. On $Z>0$, activation from the seeds reaches $v$ within $h$ rounds. With $R$ the number of common leaf images of two independent embeddings at $v$,

```math
 \mathbb E Z=p^M,\qquad
 \frac{\mathbb E Z^2}{(\mathbb E Z)^2}=\mathbb E p^{-R}.
```

We bound the contribution of $R>0$ to the last expectation uniformly conditional on the first embedding.

### The price of prescribed matches

Select $r\ge 1$ leaves of the second tree and prescribe distinct images for them among the first tree's leaves. Mark the selected leaf positions. Working upwards, mark an internal position exactly when at least two of its children are marked. These marks depend only on the chosen positions, independently of the seed experiment.

Let $n_i$ count internal positions with exactly $i$ marked children. Write $t=n_1+n_2$. At the root let $\eta$ indicate at least one marked child and $\delta$ indicate that the root is marked. Let $I$ count nonroot internal positions with at least one marked child. Counting marked nonroot positions gives

```math
 r=n_1+n_2+2n_3+\delta,\quad
 I=n_1+n_2+n_3-\eta,\quad
 I-r/2=t/2-\eta-\delta/2,\quad I\le r.
```

The probability of the prescribed matches is at most

```math
 (6/q)^{r+I}. \tag{11}
```

First assign possible images to all marked nonroot internal positions in bottom-up order. There are at most two choices apiece, as the images of two marked children are already prescribed. Retain only assignments with distinct images, also distinct from $v$. The root image was fixed from the start.

For a fixed assignment expose the random embedding in its original order. At a prescribed position the next choice has probability at most $1/b$ of matching. At a nonroot internal position with just one marked child its image must be a common neighbour of its already placed parent and that child's prescribed image. If these coincide, successful completion is impossible by injectivity. Otherwise at most two of the $b$ choices qualify. These tests are necessary at exposure time, so their conditional bounds multiply. Summing over assignments costs a factor of at most two per prescribed internal position. This gives (11) since $2/b\le 6/q$.

### Counting the matches

For an exact nonempty overlap, take all matched leaf positions in the second tree. Partition them into maximal complete descendant subtrees, meaning that every leaf below the root of a piece is selected. A single leaf is allowed.

An internal position is mixed if it has selected and unselected leaf descendants. Each mixed position is an ancestor, possibly itself, of a mixed position with no mixed children. Each such lowest mixed position has either one or two marked children. There are at most $t$ of them, hence at most $ht$ mixed positions in total. Consequently there are at most $1+3ht$ pieces, since each is the whole tree or a child subtree of a mixed position.

Every complete piece maps inside the first tree. This follows from the leaves upwards by the three-vertex property of the first embedding. The edges of each piece then lie in the first tree because it is induced. Encode the pieces by a list of pairs giving each root position in the second tree and its image in the first. Padding with blanks to length $1+3ht$ gives at most

```math
 (5M^2)^{1+3ht}
```

lists. Each list fixes the selected positions and $r$. The first tree has maximum degree four, and the pieces have at most $3r/2$ edges altogether. Thus there are at most $4^{3r/2}=8^r$ ways to describe the remaining images along their edges.

For each list, weight the event of an exact overlap by $p^{-r}$ and bound the probability of each assignment of the leaf images by (11), dropping any prohibition on further matches when applying that upper bound. The contribution is at most

```math
 8^r(6/q)^{r+I}p^{-r}
 \le (288/C)^r q^{\eta+\delta/2-t/2}
 =2^{-r}q^{\eta+\delta/2-t/2}.
```

For all sufficiently large $q$ the number of lists for a given $t$ is at most $`q^{\max(1,t)/16}`$, since $(1+3h)\log(5M^2)=O((\log\log q)^2)$.

* For $t\ge4$, the exponent $\eta+\delta/2-t/2$ is at most $-t/8$. Summing the bounds, including the lists, gives $O(q^{-1/4})$.
* For $t\le3$ and $\eta=0$, nonempty selection forces $t\ge1$. Otherwise every internal position has zero or three marked children and any selected leaf forces marks all the way to the root. The contribution here is $O(q^{-7/16})$.
* For $t\le3$ and $\eta=1$, start at a marked child of the root and follow all marked children downwards. Each internal position reached has two or three marked children. At most $t$ levels contain any branching into two. Thus $r\ge 3^{h-1}(2/3)^t>M/12$ and $2^{-r}\le q^{-5}$. This covers even the case of complete overlap.

This proves $`\Pr(Z=0)\le \mathrm{Var}(Z)/(\mathbb E Z)^2=O(q^{-1/4})`$. Repeat the seed experiment six times independently and take the union. Add as seeds all vertices of $U$ failing in all six experiments. The expected number of seeds in $U$, including those additions, is $O(sq^{-3/2})$. Choose a realisation attaining at most that bound. Use the union, including the additions, from the start of this stage.

Discard all seeds outside $U$. In the original graph every vertex of $B$ is active after one real round. Every vertex of $U\setminus B$ has only real neighbours in the augmented graph. By induction, all real activations in that graph are reproduced in the original one with at most one round of delay. This proves the lemma.

## Applying the lemma at two scales

The planar unit graph has the required common neighbour bound by circle intersection. Summing $\binom{\deg(v)}2$ gives at most $2\binom n2$ in an extremal graph. Cauchy–Schwarz gives $F=O(n^{3/2})$, hence $A\gtrsim\sqrt n$. In particular $m\sqrt L\le m^{3/2}\le\sqrt n=O(A)$.

For bounded $L$ use [Theorem 4](ANCHORS.md). In fact if $d\le AL^2$ then $\sqrt{Ad}\le AL$, and otherwise the minimum in the statement is $\sqrt{Ad}$. Also, for arbitrary $L$ and $d>AL^2$, Theorem 4 gives the first two conclusions immediately. For now take $L$ large and $d\le AL^2$.

Start with no active vertices. At a stage with inactive set $S$ of size $s$ let $B$ be as in the lemma. Repeatedly delete vertices outside $B$ from $S$ while their degree in the remaining set is below $q$. Call the survivors $U$ and the number deleted $w$. Count all original edges incident with deleted vertices, charging each once on deletion. Each deletion sees fewer than $q$ remaining neighbours and at most two neighbours outside $S$. By [replacement and sampling, (9)](ANCHORS.md#replacement-and-the-order-of-activation),

```math
 \frac{w(w-1)}{A}-d\le F(w)-d\le(q+2)w. \tag{12}
```

For $w=0$ use $F(0)=0$.

While $s>256AL$, use $q=\lfloor s/(8A)\rfloor$. Then $w<s/2$. Indeed, if $w\ge s/2$, (12) gives $w\le 1+s/8+2A+2Ad/s<s/2$. Apply the lemma to activate $U$, leaving fewer than $s/2$ inactive vertices. At this stage, with $x=s/(AL)$, the seed cost is $O(A/\sqrt{Lx})$, and we take $O(H(Lx))$ rounds.

At $s\le256AL$ use a final stage with $q=\lfloor L/8\rfloor$. For $w\ge m$, disjoint translated copies of an extremal $m$-point configuration show

```math
 F(w)\ge\lfloor w/m\rfloor F(m)\ge wL/2 .
```

By (12), $w\le4d/L$ for large $L$. Thus in all cases $w\le m+4d/L$. The lemma activates $U$ at cost $O(A/\sqrt L)$ in $O(H(L))$ rounds. Declare any remaining inactive vertices anchors at the very end. They cost at most $m+4d/L$.

Taking all seeds as anchors and retaining the order of activation gives the claimed count by the geometric decrease of $s$. The rank and rational recovery assertions follow from the two independent directions and three-parent circumcentre argument of Theorem 4.

## Fields and the fixed exponent

If $T$ is the total number of rounds, assign each anchor coordinate weight $9^a$ where $a$ rounds preceded the introduction of that anchor. The [weighted degree proof](ANCHORS.md#a-weighted-degree-bound) works unchanged with final degree bound $8\cdot 9^T$ for the sum of squares. The corresponding contribution to the logarithm of the number field degree per anchor is at most $2(\log 8+(T-a)\log 9)$.

For an early stage at scale $x$ there are $O(1+\log x)$ stages still to run including that stage, each taking $O(H(Lx))$ rounds. There is at most one early stage per dyadic interval $[2^i,2^{i+1})$. Hence the early contribution is at most a constant times

```math
 \frac{A}{\sqrt L}\sum_{i\ge0}2^{-i/2}(1+i)H(2^{i+1}L)
 =O\left(\frac{A H(L)}{\sqrt L}\right).
```

Here $H(2^{i+1}L)=O(H(L)+\log(2+i))$. The final lemma application costs the same order, and the last anchors cost $O(m+d/L)$ since no rounds remain. This proves part 2.

Finally the anchor count $a_0$ satisfies $a_0-d\le O(A/\sqrt L)$ uniformly in $d$. For sufficiently large $L$ use the first assertion and absorb the constant times $d/L$ into $d$. For bounded $L$ use $C\sqrt{Ad}\le d+C^2A/4$. Thus out of $F-d$ contacts one can select two earlier independent directions at each of $n-a_0$ vertices with

```math
 (F-d)-(n-a_0)\le F-n+O(A/\sqrt L).
```

Insert this in [the selection and integration argument](SINGULARITY.md#why-two-contacts-save-one-power). The lower bound is unchanged. This proves part 3.
