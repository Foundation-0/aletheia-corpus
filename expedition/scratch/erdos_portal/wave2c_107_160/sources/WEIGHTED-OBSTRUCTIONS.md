# Necessary conditions for a smallest weighted obstruction

14 December 2026 · [ProofAtlas rank 214](https://www.proofatlas.ai/open-problems/#problem-erdos-szekeres-convex-polygon-problem-happy-ending-problem) · [Erdős 107](https://www.erdosproblems.com/107) · [Issue #394](https://github.com/1337isnot1337/solved-conjectures/issues/394)

This reduction applies to **arbitrary** planar point sets in general position. It is conditional on a failure of the Erdős–Szekeres formula and does not prove that such a failure exists or rule it out. In particular the points need not admit any nontrivial cluster decomposition.

## 1. Weighting the extreme points

Fix $`s\ge3`$ and set
```math
 B=2^{s-1},\qquad T(h)=\sum_{j=0}^{h-1}\binom{s-1}{j},\qquad T(0)=0.
```
Ordinary points have weight and mass one. Some **vertices of the full convex hull** may instead be designated anchors. An anchor of integer weight $`1\le h\le s`$ has mass $T(h)$. A configuration is feasible if every subset in convex position has total weight at most $s$. An obstruction is a feasible configuration of mass greater than $B$.

**Equivalence.** An obstruction exists exactly when the ordinary polygon conjecture fails at polygon size $`s+1`$.

One direction just takes no anchors. For the other, rotate so all horizontal coordinates are distinct. Replace each anchor by a cluster of $T(h)$ points of convex capacity at most $s$, with longest outward chain of length at most $h$ in vertices. Tilt and flatten each cluster along a strictly supporting line of finite slope through its center, and shrink it about the center. All other blocks are on the inward side of every line through two points of the cluster. All orientations on three different blocks agree with the original ones. This is the [ordered-cluster construction](PROOF.md).

Here is the binary construction for this application. Use the horizontal
order and initially bound the cup length by $h$. For $h=1$ take a singleton.
Given the construction for $h-1$, put to its right a classical
[cup–cap example](https://www.numdam.org/item/CM_1935__2__463_0/)
of size $\binom{s-1}{h-1}$ with cup length at most $h$ and cap
length at most $s-h+1$. When one length is one this is a singleton.
Lift the right set until all cross slopes exceed all internal slopes.
A mixed cup takes at most one point on the right. In a convex subset
meeting both sides, the lower chain takes at most one point on the
right and the upper chain at most one on the left, in each case the
corresponding endpoint. The total is at most $(h-1)+(s-h+1)=s$.
The right set alone has convex capacity at most $s$ by its chain bounds.
This gives the size $T(h)$ by induction. Reflect to bound the cap
length instead when the supporting line is upper. This specializes
the [binary construction in the research record](https://github.com/1337isnot1337/solved-conjectures/blob/c5779e164f53b347e10b59d46a14f7af133cf573/research/erdos-szekeres-convex-polygon/README.md#solving-the-recurrence).

A convex subset meeting more than one block meets a convex subset of centers, by choosing one representative in each. At an upper supporting cluster, three selected points forming a cup together with a selected external point would place the middle point of the cup inside the triangle of the other three. Indeed the external point lies strictly below the three internal lines and is horizontally outside the cluster. So all selected points there form a cap. The lower case is reflected. Thus the total cardinality is at most the weight of the selected centers. Single-block selections also have size at most $s$. This yields an ordinary obstruction of the same mass.

## 2. Minimality and deletion

Suppose an obstruction exists. Choose one minimizing the number $k$ of ordinary points, with $s$ fixed. Write $P$ for its point set.

* We have $`k>0`$, since anchors alone are in convex position and $T$ is superadditive on arguments summing to at most $s$ by binomial symmetry and unimodality.
* Every hull vertex is an anchor. Otherwise designating it as an anchor of weight one reduces $k$ without changing mass or feasibility. Thus there are at least three anchors.
* The mass is exactly $`B+1`$, since removing any one ordinary point preserves feasibility. More generally **every** feasible configuration with at most $k$ ordinary points has mass at most $`B+1`$, with equality possible only with exactly $k$ ordinary points and all hull vertices designated.

Here is a quantitative deletion consequence. For an anchor $p$ of weight $h$ put $`b=\binom{s-1}{h}`$. Given any set of other anchors of total mass $`M\lt b`$, consider all convex subsets of weight exactly $s$ that contain $p$ and avoid those anchors. Any set of ordinary points hitting all these subsets has size at least $`b-M+1`$. Indeed otherwise delete the prescribed anchors and the hitting set, and increase the weight of $p$ by one. This is feasible by the hitting property and integrality, and gains $b$ in mass against a loss at most $b$. If any ordinary point was removed this contradicts minimality. If none was removed the gain is strict, contradicting the mass bound. Here $`h\le s-2`$ by the presence of two other anchors.

**Size of the ordinary part.** For $`s\ge5`$ we have
```math
 \max h\le s-3,\qquad k\ge \binom{s-1}{2}.
```
Indeed if one weight is $`s-2`$, there are just two other anchors, of weight one. Then $`k=T(2)-1=s-1`$. No three other points can form a convex quadrilateral with the heavy anchor. Order those other points by angle at the anchor in an open half-plane. In every triple the middle point must lie inside the triangle of the anchor and the outer two, since the anchor is extreme and the outer rays preclude the other containments. Thus all triples in angular order have the same orientation, so all $`s+1`$ other points are in convex position, impossible.

With weights at most $`s-3`$ and at least three anchors, the largest possible anchor mass is at most $`T(s-3)+T(2)+T(1)`$. To see this, increase the total weight to $s$ if necessary, then transfer units toward larger weights up to the cap, keeping at least three positive entries. A transfer from $i$ to $`j\ge i`$ never decreases mass since $`i-1\le j\le s-i`$ and the binomial row is symmetric and unimodal. This gives the stated bound on $k$ by subtraction.

## 3. Every subset of the ordinary points has the sharp joint bound

For **any** nonempty subset $C$ of the ordinary points and **any** horizontal order induced by a rotation with distinct first coordinates, write $a,b$ for its maximum cap and cup lengths in vertices. Then
```math
 |C|\le F(a,b)=
 \begin{cases}
 \binom{a+b-2}{a-1}, & a+b\le s+1,
 \\ T(a)+T(b)-B, & a+b\ge s+2 .
 \end{cases}
```
The two expressions agree when $`a+b=s+1`$. The first case is classical. In the second, discard everything outside $C$. Add an anchor far below of weight $`s-a`$ and one far above of weight $`s-b`$, omitting zero weights. Use a common horizontal coordinate distinct from those in $C$. With large enough displacements the anchors are globally extreme and no collinear triple arises.

With just the bottom anchor selected, three points of $C$ forming a cup cannot be selected. The middle one is inside the triangle formed by the endpoints and the anchor for sufficiently large displacement. Thus at most $a$ ordinary points can accompany that anchor. The top case is symmetric. With both anchors selected at most two points of $C$ can be selected, since among any two on the same side of the vertical line the nearer lies inside the triangle of the farther one and the two anchors for sufficiently large displacements. All tests are finite. Feasibility follows from $`2s-a-b+2\le s`$.

This configuration has at most $k$ ordinary points. Even if it has exactly $k$, at least one ordinary point is a hull vertex since there are at most two anchors. The mass bound from Section 2 is therefore $B$, giving the formula by $`T(s-j)=B-T(j)`$. This uses the padding idea of the joint profile equivalence attributed to Erdős, Tuza and Valtr in [Baek–Balko, equation (2)](https://doi.org/10.4230/LIPIcs.SoCG.2025.13). Minimality is what permits the sharp joint estimate even at a hypothetical first obstruction.

## 4. Two tests of an obstruction

**Half-planes.** Take an ordinary point $p$ and an open half-plane $H$ whose boundary goes through $p$ and no other point. Write $M_H$ for the mass strictly in $H$ and $L_H$ for the largest weight of a subset of $`P\cap H`$ in convex position together with $p$, excluding $p$ from the weight. The empty choice gives zero. Then
```math
 M_H\le T(L_H),\qquad L_H+L_{H'}\ge s
```
where $H'$ is the opposite open half-plane. Retain only that side and $p$, making $p$ an anchor of weight $`s-L_H\ge1`$. The new configuration is feasible, has fewer ordinary points and hence has mass at most $B$. This proves the first bound. The first bound works also for every subset of the points in the open half-plane, using just its own mass and its own maximum with $p$. The two full side masses sum to $B$, giving the second by strict increase and symmetry. In the equality case both side masses must attain their respective bounds.

**Clusters.** Suppose $C$ consists of ordinary points consecutive in some horizontal order. Require that orientations of triples meeting $C$ and its complement are unchanged by substituting points of $C$ in their horizontal order, with the exterior points fixed. If $C$ has at least two points, its cap and cup lengths must satisfy
```math
 a+b\le s .
```
In particular this exclusion does **not** require the exterior points to be in convex position.

To prove it, divide the exterior points into those below and those above a line through two members of $C$. By the mixed signs this division is independent of the pair. On the below side retain those exterior points and one representative of $C$ as a new anchor of weight $a$. Use the above side with weight $b$ for a second configuration. Each representative is supported by the dividing line through it and a second member of $C$. Old anchors remain extreme by restriction.

Both configurations are feasible. For the below side, in any convex selection containing the representative, substitute a longest cap in $C$. Its edges support the union. Each selected exterior point remains extreme. An enclosing triangle using a single cap point would already work with the representative by the triple signs. With two cap points and one exterior point the two rays from that exterior point have the same orientation against the point to be enclosed, so containment is impossible. Three cap points are excluded by horizontal order. This proves feasibility by the original weight bound, and the above side uses a cup instead.

Each new mass is at most $B$ by minimality. Consequently
```math
 B+1-|C|+T(a)+T(b)\le 2B.
```
If $`a+b\ge s+1`$, Section 3 would give $`|C|\le T(a)+T(b)-B`$, a contradiction.

## Scope

The [convex quotient theorem](ARBITRARY-SLOPES.md) bounds a class of substitutions for sufficiently large $s$. The obstruction tests here work for each $`s\ge3`$ separately, with no size threshold. They give necessary conditions only. In particular the half-plane inequalities need not yet produce a forbidden polygon when both side lengths are large, and no argument here forces a cluster with the excluded lengths. See the [source comparison and review](SLOPE-AUDIT.md). No formal verification.
