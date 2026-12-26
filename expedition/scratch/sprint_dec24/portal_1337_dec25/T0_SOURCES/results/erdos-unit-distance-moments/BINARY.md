# Two directions at almost every point

A refinement of [Theorem 5](TREES.md) for the plane in [Erdős 1085](https://www.erdosproblems.com/1085).

Two earlier neighbours suffice for two independent rows of the Jacobian if the neighbours are not antipodal. A pair of points may have two common neighbours. To handle that ambiguity we keep track of both possible parents, using an edge bound on small sets to control coincidences. The resulting estimate concerns rank and integration. Rational recovery of the coordinates still uses three parents.

Write $F=F(n)$ for the maximum number of unit pairs, $A=n(n-1)/F$ and

```math
 D=\max\left(\{1\}\cup\{F(j)/j:1\le j\le n,\ F(j)\le A\}\right).
```

We use the classical planar bound $`F(j)=O(j^{4/3})`$. Recall the [crossing number argument of Székely](https://doi.org/10.1017/S0963548397002976). On each unit circle centred at a point of the set and carrying at least three points, join consecutive points by arcs, including the closing arc. Keep one edge per pair. At most two circles contribute any one pair, so at least $`F(j)-j`$ edges remain. No arc passes through another vertex. There are $`O(j^2)`$ crossings after separating any multiple intersections and tangencies, since two different circles meet at most twice. The crossing lemma gives the bound. In particular $`A\gtrsim n^{2/3}`$ and $D$ is at least the parameter $L$ of Theorem 5 for all large $n$. Thus $`D\gtrsim\log n`$ by the [elementary construction](MOMENTS.md#a-scale-using-one-fixed-interaction).

**Theorem 6.** In any configuration with $F-d$ unit pairs there is an ordering in which all but

```math
 O\left(\frac A D+\min\{d/D,\sqrt{Ad}\}\right)
```

vertices have two earlier unit neighbours in independent directions. Consequently the Jacobian of the squared unit edge lengths has rank at least twice the number of these vertices. The exponent of the [fixed Gaussian integral](SINGULARITY.md) satisfies

```math
 \frac32\le n+g(n)-F\le O(A/D).
```

This leaves the growth of $F(n)$ open.

## A graph lemma with forbidden pairs

Let $G$ be a finite simple graph. Assume any two distinct vertices have at most two common neighbours, and any $k$ vertices span at most $`K k^{4/3}`$ edges. At each vertex forbid a matching of pairs of its neighbours. A vertex activates if it has two active neighbours whose pair is allowed. Activation is permanent.

**Lemma.** Suppose $`B\subseteq U`$, where vertices of $B$ will be active after one round, and each vertex in $`U\setminus B`$ has at least $q$ neighbours in $U$. We can activate $U$ in $`O(1+\log\log(3+q))`$ rounds by adding $`O_K(|U|/q^2)`$ initial seeds in $U$, for any positive integer $q$.

For bounded $q$ take all vertices of $U$. Now suppose $q$ is large. Let $h$ be least with $`M=2^h\ge 64\log_2 q`$.

### Reducing the maximum degree

Keep the union of $q$ incident edges chosen at each vertex of $`U\setminus B`$ inside $U$. Split every vertex of degree at least $q$ into copies by partitioning its incident edges into groups of sizes between $q$ and $2q$. Keep one copy of each vertex of smaller degree. There are at most $`3|U|`$ copies altogether by the sum of the degrees. Each edge is used just once. Distinct neighbours of a copy have distinct original vertices. Transfer the forbidden pairs accordingly.

The copies of one vertex have disjoint sets of projected neighbours. For two different originals, common neighbours of copies project injectively to common neighbours of the originals. The edge bound also passes to the copies since edges project injectively. At each copy of a vertex of $B$ of degree below $q$, attach a fresh tree of height $h$ with $q$ children per nonterminal vertex. Forbid no new pairs. This preserves the common neighbour bound, and adds at most $k$ edges on any $k$ vertices. The maximum degree is at most $2q$. Every vertex within distance less than $h$ of an original copy has degree at least $q$.

### A random binary tree

Fix a copy as root. Map an ordered complete binary tree of height $h$ into the augmented graph by choosing the image of each child uniformly among all neighbours of its parent's image, independently given its parent. Initially allow coincidences. The chance of any repeated vertex or forbidden sibling pair is $`O(M^2/q)`$ by sequential exposure. Work with the following additional conditions.

For each position $u$ let $x_u$ be its image. At an internal position define its **alternative**, if one exists, to be the common neighbour of its two children's images other than $x_u$. There is at most one when the images are distinct. The candidates at a position are its image and its alternative, if present.

For different positions at the same depth require the following.

1. Their candidate sets are disjoint.
2. Two candidates, one at each position, can have a common neighbour only if both are the original images and the positions are siblings.

Call a map good if it is injective, all sibling pairs are allowed, and these conditions hold. We prove its probability is at least $1/2$ for large $q$. We count bad events together with injectivity in the original independent experiment. This avoids assuming independence after imposing the conditions.

Every ball of radius two has $`O(q^2)`$ vertices. Between two such balls there are $`O_K(q^{8/3})`$ edges by the hypothesis on their union. The following counts use ordered edges, at most doubling this bound.

* **Two nonsibling images.** Fix the image $d$ of the first position's grandparent and $e$ of the other position's parent. The paths $`d,a,x`$ and $`e,y`$ to the two positions use separate unexposed choices, even if the grandparent is shared. If $x,y$ have a common neighbour $z=e$, then $x$ is adjacent to $e$. There are $`O(q)`$ such choices of $x$ and at most two choices of $a$ for each, since $`x\ne d`$. This costs $`O(1/q)`$ in probability. Otherwise $xz$ is an edge between the two balls about $d,e$. For each such edge there are at most two choices of $a$ and two of $y$ by the common neighbour bound and $`z\ne e`$. Each specified triple of choices has probability at most $`q^{-3}`$. This costs $`O_K(q^{-1/3})`$.
* **One candidate is an alternative.** Fix the image $d$ of the parent of its position and expose the other position and its children, if any. Fix one of their resulting candidates $c$ at that other position. The three choices still to be made are the image $x$ of the first position and the images $a,b$ of its ordered children. If its alternative $w$ equals $c$ or has a common neighbour with $c$, the edge $aw$ lies between the balls about $d,c$. Given $aw$, there are at most two choices of $x$ common to $d,a$ and at most two choices of $b$ common to $x,w$, since $`a\ne d`$ and $`x\ne w`$. This again costs $`O_K(q^{-1/3})`$. The two positions can be siblings here. Their choices are independent given the parent.

There are $`O(M^2)`$ comparisons. The union bound proves the claim.

### Overlaps and seeds

From now on sample maps conditional on being good. Independently seed each vertex of the augmented graph with probability $`p=C_2/q^2`$. Here $C_2$ is a sufficiently large constant depending only on $K$. Given the seeds let $Z$ be the conditional probability that all leaves of a sampled map are seeds. If $`Z>0`$ the root activates within $h$ rounds. For two independently sampled good maps let $R$ count the common leaf images. Then

```math
 \mathbb E Z=p^M,\qquad \frac{\mathbb E Z^2}{(\mathbb E Z)^2}=\mathbb E p^{-R}.
```

Fix the first good map. In the second tree mark the $`r\ge1`$ leaves whose images coincide with first-tree leaves. Mark a parent when both children are marked. Complete marked subtrees maximal by inclusion will be called pieces, including isolated marked leaves.

**Each piece has the same leaf set as a subtree of the first tree of the same height.** More precisely its root image is a candidate at the corresponding position of the first tree. Induct from the leaves. The two child subtrees correspond to distinct positions at the same depth since their nonempty leaf sets are disjoint. Their root images have a common neighbour. Goodness forces them to be the original images at sibling positions. Their common parent in the second image is therefore a candidate at the parent position in the first tree. This proves the assertion. It also shows that within a piece all leaf identifications are given by swapping children at internal positions.

Let $t$ count internal positions with exactly one marked child. Call these positions forks. Let $`\eta`$ indicate that the root has at least one marked child, including the case when both are marked, and $`\delta`$ indicate a marked root. The number of internal positions with two marked children is $`r-t-\delta`$ by counting marked nonroot positions. Thus the number $I$ of nonroot internal positions with at least one marked child satisfies

```math
 I=r-\delta-\eta.
```

The basic cost of prescribing the matching will be $`O(1)^r q^{-r-I}`$. This alone gives no saving for multiple pieces. We next extract an additional saving from five-edge paths.

### Grouping the forks

Join each fork to its nearest strict ancestor that is a fork, provided the distance to that ancestor is at most three. Let $J$ be the number of resulting components. If the top fork in a component has height $k$ above the leaves, its one marked child accounts for $`2^{k-1}`$ selected leaves. These sets are disjoint for the different top forks.

Each such component has at most $`C 7^{k/3}`$ forks. On a path down from its top to any of its forks, every three consecutive steps leave at least one fork. The path cannot enter a marked child, since all its descendants are marked. In any block of three steps there are therefore at most seven choices of path. Indeed, if any of the positions at depths zero, one or two from the start of the block is a fork, at least one of the eight paths is excluded. Otherwise none can qualify. Split a path into blocks from its start, allowing at most four choices for the last zero, one or two steps. Sum the resulting geometric bound over the lengths.

Put $`\alpha=(\log_2 7)/3<1`$. Thus $`t\le C'\sum_j u_j^\alpha`$, where $`u_j=2^{k_j-1}`$ counts the selected leaves just described and $`\sum_j u_j\le r`$. For any fixed $`\varepsilon>0`$ and all sufficiently large $q$,

```math
 (4M^2)^t\le 2^r q^{\varepsilon J}. \tag{13}
```

Indeed the maximum of $`C' u^\alpha\log(4M^2)-u\log2`$ for $`u\ge0`$ is $`O((\log M)^{1/(1-\alpha)})=o(\log q)`$.

For each top fork of depth at least four, take the five-edge path from its fourth ancestor down through the fork to its marked child. The three positions strictly between the ancestor and the fork are unmarked because each has an unmarked descendant. None can be a fork by the definition of a top fork, so none has a marked child. Choose a family of vertex-disjoint such paths maximal by inclusion, of size $b$. A vertex lies on at most $`1+2+\cdots+2^5=63`$ paths since each ends at a different descendant at distance at most five. Write $C_0=378$. At most 15 top forks have depth less than four. We have

```math
 J\le C_0 b+15.
```

If $`r<M/16`$ there are no shallow top forks, since the marked child of any such fork already accounts for at least $`M/16`$ leaves. In this case $`1\le J\le C_0 b`$.

### The extra saving

Prescribe the images of the $r$ selected leaves in the second tree. Assign images to marked nonroot internal positions from the bottom up, with at most two choices apiece since both children are already prescribed. Discard noninjective assignments and those conflicting with the root. For a fixed assignment, use the original independent experiment, exposing from the root.

Each prescribed nonroot position costs at most $1/q$ in probability. Each nonroot fork costs at most $2/q$, since its image must be a common neighbour of its already exposed parent and its prescribed child, which have different images in any successful injective map.

For each chosen path, expose the five steps together as soon as its start is known, before exposing any branch off these steps. The start retains its own charge if it has one. Its end is prescribed. Given the endpoints, the middle edge lies between their radius-two balls and has $`O_K(q^{8/3})`$ possibilities. The two remaining intermediate vertices have at most two choices apiece by the common neighbour bound and injectivity. The probability is at most $`O_K(q^{-7/3})`$. This replaces the two charges at the fork and its marked child, gaining $`q^{-1/3}`$ up to a constant. The three other newly exposed positions had no charges. Off-path children can wait until after the entire path is exposed because choices below each exposed vertex are independent. The paths are disjoint, so the charges multiply.

Including the assignments and conditioning on goodness costs at most a factor of $`2^{r+1}`$. For a constant $C_1$ depending only on $K$, the probability of the prescribed matches is consequently at most

```math
 C_1^r q^{-r-I-b/3}.
```

There are $`t+\delta`$ pieces, one for each fork and one for the whole tree if the root is marked. A list of the two root positions of each piece determines the selected leaves and $r$. There are at most $`(4M^2)^{t+\delta}`$ such lists, with at most $`2^r`$ leaf identifications per list. When $`\delta=1`$ the two root positions are fixed, so the list count is one.

Take the constant $C_2$ in $`p=C_2/q^2`$ at least $`16C_1`$. For each $r,t$ the contribution to $`\mathbb E p^{-R}`$ from exact overlaps with these counts is at most the number of lists times

```math
 8^{-r} q^{\delta+\eta-b/3},
```

using the worst bound among those lists. In applying (13) one can take $`b`$ minimal among the lists with these counts, since the bound on $J$ applies also to a minimising list. Use $`\varepsilon=1/(12 C_0)`$.

* If $`1\le r<M/16`$ then $`\eta=\delta=0`$ and $`b\ge1`$. By (13) the contribution is at most $`4^{-r}q^{-1/4}`$.
* Otherwise the contribution is at most $`4^{-r}q^{2+15\varepsilon}`$, even when the whole tree is matched. With $`M\ge64\log_2 q`$ this is at most $`q^{-5}`$.

Summing over $`0\le t\le r\le M`$ with $r$ positive proves $`\Pr(Z=0)\le\mathop{\mathrm{Var}}(Z)/(\mathbb E Z)^2=O_K(q^{-1/4})`$. Repeat eight times independently, take the union of the seed sets and add every copy that failed all eight times. The expected number of seeds among the copies including the additions is $`O_K(|U|/q^2)`$. Choose an outcome attaining that bound.

Discard the attached trees and project the seeds on copies back into $U$. Vertices of $B$ activate after one real round, and the two activating neighbours of any other copy project to an allowed pair of distinct neighbours. Thus every activation of a copy is reproduced with at most one extra round. This proves the lemma.

## Returning to the integral

Use the lemma in the [two-scale argument of Theorem 5](TREES.md#applying-the-lemma-at-two-scales). The forbidden pairs at a point are antipodal pairs of unit neighbours. Three active neighbours always contain an allowed pair. Thus the definition of $B$ there and the deletion inequality (12) still apply. The common neighbour bound follows from circle intersection.

For bounded $D$ or $`d>AD^2`$, [Theorem 4](ANCHORS.md) suffices. In the bounded case use $`\sqrt{Ad}\le (AD+d/D)/2`$ if the minimum is $d/D$. Otherwise take $D$ large and $`d\le AD^2`$. Choose $m$ attaining $`D=F(m)/m`$, so $`m\le A/D`$.

While $`s>256AD`$, take $`q=\lfloor s/(8A)\rfloor`$. If the deletion count $w$ were at least $s/2$, (12) would imply $`w\le1+s/8+2A+2Ad/s<s/2`$. Thus one application leaves fewer than $s/2$ vertices inactive at cost $`O(A^2/s)`$. Summing backwards gives total cost $`O(A/D)`$.

At the last stage $`s\le256AD`$. Use $`q=\lfloor D/8\rfloor`$. For $`w\ge m`$ disjoint copies give $`F(w)\ge wD/2`$, so (12) gives $`w\le4d/D`$ for sufficiently large $D$. Activate the survivors at cost $`O(A/D)`$ and take the leftovers as seeds at cost at most $`m+4d/D`$.

The order of activation gives the claimed bound. The chosen edge rows have a block triangular minor with invertible two by two diagonal blocks. If $a$ is the seed count then $`a-d\le O(A/D)`$, since for sufficiently large $D$ the $`O(d/D)`$ term is absorbed by $d$. For bounded $D$ use $`C\sqrt{Ad}\le d+C^2A/4`$. Now use the [same selection and integration argument](SINGULARITY.md#why-two-contacts-save-one-power) with $`(F-d)-(n-a)\le F-n+O(A/D)`$. The lower bound is unchanged.
