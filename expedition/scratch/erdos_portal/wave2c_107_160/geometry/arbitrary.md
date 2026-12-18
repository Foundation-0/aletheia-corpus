# Convex quotients with arbitrary cluster slopes

14 December 2026 · [ProofAtlas importance rank 214](https://www.proofatlas.ai/open-problems/#problem-erdos-szekeres-convex-polygon-problem-happy-ending-problem) · [Issue #394](https://github.com/1337isnot1337/solved-conjectures/issues/394)

**Partial theorem.** For every sufficiently large integer $s$, let a planar set in general position have at most $s$ points in convex position. Partition it into [ordered clusters](PROOF.md) whose representatives are in convex position. Suppose the local size bound below holds for each cluster. Then the whole set has at most $`2^{s-1}`$ points.

The line modeling the slope of a cluster may cut through the representative polygon. In the earlier [supported substitution theorem](RECURSIVE-SHARP-JOINT-PROFILE.md), each slope line supports the polygon, allowing all the designated chains to be used simultaneously. The new conclusion is only the total size bound. Neither a joint profile for the output nor a decomposition of arbitrary sets is assumed to follow.

Here and below, lengths count vertices. Write
```math
 T(j)=\sum_{v=0}^{j-1}\binom{s-1}{v},\qquad
 T(0)=0,\qquad B=T(s)=2^{s-1}.
```
If the longest cap and cup of a cluster have lengths $a,b$, require its size to be at most
```math
 F(a,b)=
 \begin{cases}
 \binom{a+b-2}{a-1},& a+b\le s,
 \\ T(a)+T(b)-B,& a+b\ge s+1 .
 \end{cases}
```
The first case is the classical cup–cap bound. The second is the sharp local joint bound in the preceding work, equivalent by binomial symmetry to the sum over $`s-b\le v\le a-1`$. It holds, for example, for the decomposable sets of [Baek and Balko, Theorem 8](https://doi.org/10.4230/LIPIcs.SoCG.2025.13). Consequently the theorem gives the exact conjectured upper bound for such blocks at arbitrary slopes, subject to the ordered-cluster and convex-quotient hypotheses. For a prescribed bound on the number of points in convex position we may use that bound as $s$, even when the actual maximum is smaller.

## 1. A weighted problem on a circle

Order the centers cyclically along their convex hull. Each center divides all the other centers into two sides. In clockwise order starting just after the center, these are an initial and a final segment, either possibly empty. Each side has a positive integer weight. For an ordinary center the two weights are $a,b$, and its **mass** is $F(a,b)$. We also allow a supported center, called an anchor, with just one side containing all others. Its weight is $h$ and its mass is $T(h)$. All weights are at most $s$.

For any nonempty subset of centers, each chosen center may contribute one. It can instead contribute a side's weight if all other chosen centers lie on that side. This includes a one-center subset, where either weight is available. The hypothesis on this weighted problem is that every such sum is at most $s$.

To obtain this rule from the geometry, the clusters occupy disjoint consecutive horizontal intervals and all mixed triple orientations are fixed by the block indices. At a nonsingleton center use any line from its representative to a second point of its block. Every other center lies strictly to one side or the other, and the two sides occur consecutively around the polygon starting at this center. Give the side below the line the cap weight and the side above it the cup weight. The mixed signs ensure that every line through two vertices of a chosen cap has the other selected blocks below it whenever that expansion is used, and dually for cups. In particular the edges of each expanded chain support the union. Unexpanded vertices also remain extreme. Indeed, an enclosing triangle using three distinct other blocks would contradict convexity of the representatives. A triangle using two vertices in one other block and one in a second block is impossible because the two segments from that second block give the same strict orientation against the unexpanded vertex. A triangle within one other block cannot enclose it by horizontal order. Thus all indicated expansions coexist. A singleton can be made an anchor of weight one.

We prove the total mass bound $B$ for **every** such weighted problem. A center whose other centers all lie on one side of weight $h$ can be made an anchor, since $`F(h,b)\le T(h)`$ for every $b$. In the first case of the formula this follows from the hockey-stick identity, and in the second from $`T(b)\le B`$.

A second operation removes an ordinary center with $`a+b\ge s+1`$. Make two smaller problems. Keep the center in each, as an anchor of weight $a$ or $b$, together with all centers on the corresponding side. Restrict all other side assignments to the retained centers. The weighted condition is inherited, including when some sides become empty. The sum of the two new masses is the original total plus exactly $B$. Hence if both new totals are at most $B$, so is the original. Induction on the number of ordinary centers reduces the proof to
```math
 a_i+b_i\le s \quad\text{for every remaining ordinary center } i.
```

Let $t$ be the number of ordinary centers. The sum of the anchor weights plus $t$ is at most $s$. In particular $`t\le s`$. We will use
```math
 T(i)+T(j)\le T(i+j)\qquad (i+j\le s).
```
Indeed the first $j$ entries minimize the sum of $j$ consecutive entries of the symmetric unimodal binomial row. This proves the claim if $`t=0`$.

## 2. A large anchor

Suppose there is an anchor of weight $`h\ge s/2+2`$. Write $`k=s-h`$. Then $`t\le k`$, and by superadditivity the other anchors cost at most $`T(k-t)`$. We show that the ordinary centers cost at most $`T(k)-T(k-t)`$, which suffices by symmetry.

List them as $`1,\ldots,t`$ starting immediately after the chosen anchor, ignoring other anchors. At $i$ write $w_i$ for the weight toward this anchor and $x_i$ for the other weight. The anchor side includes all predecessors or all successors in this list. Expanding $i$ and the anchor while including those centers gives
```math
 w_i\le k-\min(i-1,t-i).
 \tag{1}
```
Pair $i$ with $`j=t+1-i`$ for $`i\lt j`$ and write $`w=k-i+1`$. As $`w_i+x_i\le s`$, the mass at $i$ is at most $`\binom{s-2}{w_i-1}`$, and similarly at $j$. If either bound in (1) is strict, the two masses sum to at most $`\binom{s-1}{w-1}`$ by Pascal and monotonicity up to the middle. In fact the two upper bounds can be taken as $\binom{s-2}{w-2}$ and $\binom{s-2}{w-1}$.

Otherwise both anchor sides are full to capacity. The side at $i$ includes all predecessors and no successors, and the reverse holds at $j$. Indeed having all successors at $i$ would exceed the bound, and adding even one successor to the predecessors would do the same. Hence without the anchor we can expand both complementary sides together, giving $`x_i+x_j\le s`$. For $`w\ge3`$ the sum of their masses is bounded by
```math
 \binom{s-2}{w-1}+\binom{2w-2}{w-1}
 \le \binom{s-1}{w-1}.
```
For the first bound maximize the convex increasing sequence $`\binom{x+w-2}{w-1}`$ at two arguments of sum at most $s$, each at most $`s-w`$. The extreme pair is $`s-w,w`$. For the second bound $`s\ge2w+4`$ and
```math
 \frac{\binom{2w+2}{w-2}}{\binom{2w-2}{w-1}}
 =\frac{w-1}{w}\prod_{a=1}^4\frac{2w-2+a}{w+a}\ge1,
```
since each factor is nondecreasing for $`w\ge3`$ and the ratio at three exceeds one. The only paired case with $`w\le2`$ is $`k=t=2`$. If tight, its two masses are $`x_i,x_j`$ and their sum is at most $`s=T(2)`$ as required.

A lone middle center costs at most $`\binom{s-2}{w-1}`$ with the same $`w=k-i+1`$. Except in the tight two-center case just handled with the entire budget, we have charged distinct coefficients of $`T(k)-T(k-t)`$. This proves the large-anchor case.

## 3. Counting ordinary centers with two large weights

Write $`l_i\le h_i`$ for the two weights of ordinary center $i$, and $`d_i=s-l_i-h_i`$. In this section we need only the simultaneous expansion rule. For any $`D,x\ge0`$,
```math
 \#\{i:d_i\le D,\ l_i\ge s/2-x\}\le 2x+20D+11.
 \tag{2}
```

First restrict to the counted centers with $`h_i\le s/2`$. Both weights are at least $`s/2-D`$. In a set of $m$ such centers call a vertex of a triple agreeing if it sees the other two on the same side. There are at least $`m(m-1)(m-3)/4`$ agreements, by splitting the other $`m-1`$ centers into two parts at each vertex and counting pairs within parts. A triple with $z$ agreements gives $`\binom z2\ge z-1`$ pairs of agreeing vertices. Summing and dividing by $`\binom m2`$, some pair has at least $`(m-5)/6`$ third vertices agreeing at both ends, for $`m\ge2`$. They can all be included while expanding both ends. Hence $`m\le12D+5`$.

On the remaining $m$ counted centers draw $`i\to j`$ when $i$ sees $j$ on its larger side. Two opposite arrows would permit a pair sum above $s$. Write $N_i$ for the outgoing neighbors. For $`j\in N_i`$, all of $`N_i\setminus(N_j\cup\{j\})`$ may accompany $i,j$ with their contributions $`h_i,l_j`$. Thus
```math
 |N_i|-1-|N_i\cap N_j|\le s-h_i-l_j=h_j-h_i+d_j .
 \tag{3}
```
This inequality also holds after restriction to any subset.

If $N_i$ is nonempty choose $`j\in N_i`$ maximizing $h_j$ there. Inside $N_i$ the outdegree $r$ of $j$ is at most $`2D+1`$. Indeed apply (3) inside $N_i$ to the $r$ arrows out of $j$. Each right side is at most $D$. The left sides sum to at least $`r(r-1)/2`$, since between those $r$ neighbors there is at most one arrow per pair. Returning to (3) for $i,j$ gives
```math
 |N_i|\le s/2+x-h_i+3D+2,
 \tag{4}
```
using $`h_j\le s-l_j\le s/2+x`$. The bound holds also at outdegree zero.

If every pair carries an arrow, averaging (4) gives $`m\le2x+6D+5`$. Otherwise choose a pair $i,j$ with no arrow. They can both take their smaller weights while including every other center outside $`N_i\cup N_j`$. Therefore
```math
 m\le 2+|N_i|+|N_j|+s-l_i-l_j\le 2x+8D+6.
```
Adding the two counts proves (2).

## 4. Comparing the masses

We prove that no sequence of failing configurations with $`s\to\infty`$ exists. By Section 2 assume every anchor weight is at most $`H=\lfloor s/2+2\rfloor`$. Write $`m=s/2`$, allowing half-integers, and normalize masses by $B$. We take subsequences as needed and suppose $`t/\sqrt{s}\to c`$ in $`[0,\infty]`$, with $`t\ge1`$.

For the ordinary centers, take $`D=\lceil4\log_2 s\rceil`$. Those with $`d_i>D`$ have total normalized mass $`o(1)`$ by the bound $`2^{s-d_i-2}`$ on each mass. For the others put $`x_i=m-l_i`$. Each normalized mass is at most
```math
 b_s(x_i)=2^{1-s}\binom{s-2}{m-1-x_i}.
```
This function decreases on the nonnegative lattice of admissible arguments. By Stirling's formula, uniformly on bounded ranges of $`x/\sqrt{s}`$,
```math
 b_s(x)=\frac{1+o(1)}{\sqrt{2\pi s}}\exp(-2x^2/s).
```
Let $`\Phi`$ be the standard normal distribution function. By (2), in order of increasing $x_i$ the $j$-th argument is at least $`(j-O(\log s))/2`$. Consequently the limsup of the total normalized ordinary mass is at most
```math
 \int_0^c \frac{1}{\sqrt{2\pi}}e^{-z^2/2}\,dz=\Phi(c)-1/2.
 \tag{5}
```
Indeed round the lower bounds up to the admissible lattice, starting at its least nonnegative point. The first $`O(\log s)`$ terms cost $`o(1)`$ and the remaining majorant is a Riemann sum. For $`c=\infty`$, each argument past the initial terms occurs at most twice in this majorant. Its tail beyond $`R\sqrt{s}`$ is bounded by the corresponding binomial tail, which vanishes as $`R\to\infty`$ by Chebyshev's inequality.

For the anchors use the following bound. If all weights are at most $H$ and sum to at most $`s-t`$, the total mass is at most
```math
 T(H)+T(\max(0,s-t-H)).
 \tag{6}
```
Indeed one may transfer a unit from a smaller positive weight $i$ to a larger $`j\lt H`$ without decreasing the sum, since $`i-1\le j\le s-i`$ implies $`\binom{s-1}{j}\ge\binom{s-1}{i-1}`$. Fill to the cap and repeat. Here $`2H\ge s`$.

If $`0\lt c\lt\infty`$, the upper bound (6) divided by $B$ tends to $`1/2+\Phi(-2c)`$ by the binomial central limit theorem. Adding (5) gives a number strictly below one. If $`c=0`$, the gap from (6) to $B$ is the sum of $t$ binomial coefficients in row $`s-1`$, all within $`o(\sqrt{s})`$ of the center. Each is asymptotically twice the largest coefficient of row $`s-2`$, which by itself bounds any one ordinary mass. This handles even bounded positive $t$.

It remains that $`c=\infty`$. In this case (5) allows at most one half in the limit. Let $h$ be the largest anchor weight, zero if there are no anchors. To have a failing sequence we must have
```math
 h=m+o(\sqrt{s}).
 \tag{7}
```
Indeed the normalized anchor bound (6) tends to $`1/2`$. If $`h\le 2s/5`$ even $`sT(\lfloor 2s/5\rfloor)/B`$ tends to zero by the binomial exponential tail. For $`h>2s/5`$, filling to the actual cap $h$ by the same transfers costs at most $`T(h)`$ plus two terms of index at most $`(s-t)/2`$ each. The latter terms are $`o(B)`$. Thus any subsequence with $`h\le m-\eta\sqrt{s}`$ for fixed $`\eta>0`$ has normalized anchor mass bounded strictly below one half. This proves (7).

Choose such a largest anchor and list the ordinary centers following it as in Section 2. Fix $`R>0`$ and consider just the centers with $`d_i\le D`$ and $`x_i\le R\sqrt{s}`$. For any of these the number of other ordinary centers on its anchor side is at most
```math
 s-h-l_i\le x_i+|m-h|.
```
This follows by expanding that center and the anchor. By the circular split, each considered center lies within the first or last $`R\sqrt{s}+|m-h|+1`$ positions. Except for $`o(\sqrt{s})`$ centers, $`x_i>D+|m-h|`$ by (2) and (7). At each nonexceptional center the larger weight $`h_i=m+x_i-d_i`$ exceeds both $m$ and $`s-h`$, so its anchor side must carry the smaller weight.

We need a bound on the **number** of nonexceptional centers near the
two ends together. An anchor side may extend past the anchor, so we
allow both ends to be occupied. For any cutoff $0\le x\le R\sqrt{s}$
retain just the nonexceptional centers under consideration with
$x_i\le x$. Their anchor sides each contain at most $x+|m-h|$ other
ordinary centers. Because this is $o(t)$, the side at a retained
center near the start of the list runs backwards to the anchor and
the side near the end runs forwards to it. Each such side contains
the whole intervening segment up to the anchor.

If only one end is occupied, the retained center farthest from the
anchor there sees every other retained center on its anchor side.
If both ends are occupied, take the farthest retained center at each.
At least one sees the other on its anchor side. Otherwise the two
could expand simultaneously with weights greater than $m$.
The side that sees the other center runs through the anchor and
contains the full segment up to that other center. Thus once again
it contains every other retained center. The number retained is
at most $x+|m-h|+1$. Restoring the $o(\sqrt{s})$ exceptions gives
the bound $x+o(\sqrt{s})$ in place of (2), uniformly over these
cutoffs. Applying the same Riemann sum as in (5) now gives at most
```math
 \int_0^\infty \frac{1}{\sqrt{2\pi}}e^{-2z^2}\,dz=1/4
```
for the limsup of the ordinary mass, after sending $R$ to infinity. For clarity, the discarded tail $`x_i>R\sqrt{s}`$ contributes at most $`O(R\sqrt{s})`$ copies of $`b_s`$ at the cutoff plus the twice-repeated binomial tail by (2), tending to zero in this order of limits. This contradicts failure even with the limiting anchor contribution of one half. All cases are proved.


## Scope and checks

The [original problem](https://www.numdam.org/item/CM_1935__2__463_0/) asks for the exact forcing number for every polygon size. In this result one sets the capacity one below the desired polygon size. The proof by subsequences supplies no numerical cutoff. It uses no bound on the number of clusters other than the one forced by the geometry. It does require the representatives to be convex. In (3) the entire common set is counted, which need not work for a nonconvex set of representatives.

The [general bound of Hu, Shao and Shen](https://arxiv.org/abs/2611.29344v4) and the [reported fourth-root bound](https://doi.org/10.5281/zenodo.25154297) address arbitrary sets with an error in the exponent. Neither estimate is used here. The earlier cluster results supply the geometric setup and local profiles. The arguments for the circular side assignments and normalized mass comparison are given above. The search recorded in [issue #394](https://github.com/1337isnot1337/solved-conjectures/issues/394) is bounded. The [audit](SLOPE-AUDIT.md) records the internal review and the correction of the final count. No priority is claimed.

**Author checks.** Run [check_slopes.py](check_slopes.py) with Python 3. It checks an integer realization with four three-point clusters, every slope line splitting the other centers. It tests the mixed signs and the maximal simultaneous expansion for each selection of two or more centers. Exhausting the point subsets gives maximum convex size seven. It also checks 160,190 saturated pairs in Section 2 through capacity 128. These finite checks do not establish the asymptotic argument. For that argument the two distinct uses of the binomial limit matter. A vanishing ratio of ordinary centers to the square root of capacity requires the local coefficient comparison, and an unbounded ratio requires the two-end count. The fixed positive ratio estimate alone would leave both ends open. No Lean formalization or external refereeing.
