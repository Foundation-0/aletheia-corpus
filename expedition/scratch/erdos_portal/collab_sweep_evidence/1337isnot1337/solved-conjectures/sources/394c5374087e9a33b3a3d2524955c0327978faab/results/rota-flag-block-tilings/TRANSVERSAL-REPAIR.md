# Controlling the cost of exchanges in Rota’s basis conjecture

[Issue #298](https://github.com/1337isnot1337/solved-conjectures/issues/298) · [ProofAtlas 453](https://www.proofatlas.ai/open-problems/#problem-rota-basis-conjecture) · [Earlier lattice argument](https://github.com/1337isnot1337/solved-conjectures/blob/cc9e60293f59109c94f88fd9458bc8a4ff6db767/research/rota-basis-conjecture/RAINBOW-LATTICE.md)

**Partial theorem, 14 December 2026.** There is an absolute constant $C$ with the following property. Let the ground set of a rank-$`n`$ matroid consist of $n$ disjoint bases $`B_1,\dots,B_n`$, called colors. For every integer

```math
 k\ge C n^{5/2}\bigl(\log(2n)\bigr)^{3/2}
```

there are $kn$ rainbow bases, with repetitions allowed, using every element exactly $k$ times. A rainbow basis takes one element of each color. The rank $n$ is positive. The matroid can be arbitrary. For $n=1$ the assertion follows by repeating the only basis. Rota asks for $k=1$, which remains open.

[Lin, Theorem 1.2](https://hexagonmath.org/pdf/2612.01759v1) gives $2n^5$ by reserving pairs of interchangeable rainbow bases and correcting a rounded fractional decomposition. We use that strategy. The two costs in our bound are

- $O(n^2)$ copies of the ground set to pay for one collection of pairs, by a simultaneous estimate on **every** rank inequality,
- $`O(\sqrt n\log^{3/2}(2n))`$ copies of each pair to correct rounding errors.

The first estimate uses a directed cycle inside a single exchange step. The second uses vector balancing on ordered intervals. A consistent choice of one root element per cell keeps transfers between components from disturbing any proper subtree.

## 1. Rank budgets

Write $w$ for the all-ones vector. Replace the matroid by the matroid $N$ of the smallest face of its base polytope containing $w/n$. Indeed $w/n$ is the average of the input bases, so every input basis belongs to the face. Expose the face by a weight vector. The greedy rule says a basis belongs to it exactly when it takes full rank on every initial union of weight levels, which gives the direct sum of the successive restriction-contraction minors. Thus every basis of $N$ is an original basis. Denote the rank in $N$ by $r$ and its components by $`C_1,\ldots,C_c`$. Put $r_a=r(C_a)$. Each cell $`B_i\cap C_a`$ has size $r_a$.

For any set $F$ and basis $D$ define

```math
 b_F(D)=r(F)-|D\cap F|,\qquad
 \delta_F=nr(F)-|F|=\sum_i b_F(B_i).
```

If $`\delta_F=0`$, every basis of $N$ has $`b_F(D)=0`$ since $w/n$ is in the relative interior of the face. All other budgets are positive integers.

Let $\mathcal F$ consist of the flats of $N$ and the sets obtained by omitting a single element from the ground set $E$. Suppose we set aside a list of $T\lt kn$ rainbow bases with sum of incidence vectors $v$. The vector $kw-v$ is a nonnegative fractional combination of rainbow bases of total weight $kn-T$ provided that

```math
 \sum_{D\text{ set aside}} b_F(D)\le k\delta_F
 \qquad(F\in\mathcal F). \tag{1}
```

Indeed these are the upper rank inequalities for $kw-v$. The sets omitting one element are included because they need not be flats. Since the vector has total $(kn-T)n$, the complementary inequalities give nonnegativity. Now taking closures gives all remaining rank inequalities. After division by $kn-T$ we are in the base polytope of $N$ with color sums one. [Edmonds’ matroid intersection polytope theorem](https://www.math.uwaterloo.ca/~whcunnin/coming.of.matroids.pdf) gives the asserted combination. Intersect with the independent set polytope of the partition matroid allowing at most one element per color. Every common independent set in the resulting combination has size $n$ because their mean size is $n$ and none is larger.

## 2. A random exchange across any cut of a cell

Fix a nontrivial bipartition of a cell. Extend it to $`B_i=P\sqcup Q`$ by putting the other cells into $Q$. We construct two rainbow bases $D,D'$ differing only in color $i$, crossing the prescribed cut, with

```math
 \mathbb E\big[b_F(D)+b_F(D')\big]\le 5\delta_F \tag{2}
```

for every set $F$, using the same distribution for all $F$.

Choose $x$ outside both closures of $P,Q$. Otherwise those two flats cover the ground set and their ranks sum to $n$. They have rank-zero intersection, and taking a basis in each gives a basis of their union. This gives a direct sum separating the two parts of the cell, impossible. Say $`x\in B_j`$. Start with $`S=\{x\}`$ and a basis $D$ obtained from $B_i$ by replacing one element by $x$. Maintain these invariants.

1. $S$ contains one element from each color already used, never color $i$.
2. $`D=S\sqcup U`$ with $`U\subseteq B_i`$.
3. In $N/S$ of rank $s$, the ranks of $P,Q$ add up to at least $s+1$.

The third assertion holds initially by the choice of $x$. At a step with $s\ge2$, let $Y$ be the next unused input basis other than $B_i$. If the rank sum is $s+1$, let $H$ be the intersection of the closures of $P,Q$ in $N/S$. Its rank is at most one by submodularity since $B_i$ spans. If the sum is greater, let $H$ consist of the loops of $N/S$. Contracting any $y$ outside $H$ preserves the third invariant. In the first case at most one of the two ranks drops, and in the second case the surplus covers both drops.

The choice of $y$ must also control the cost of updating $D$. Make a directed graph on $`U\setminus H`$, nonempty since $U$ is a basis of $N/S$. For each vertex $u$ do the following.

- Choose $`y\in Y\setminus H`$ with $Y-y+u$ a basis of $N$. This is possible because the members of $Y$ in the fundamental circuit of $u$ span $u$, and $H$ is a flat of $N$ containing $S$ when interpreted on the original ground set.
- Choose $`v\in U\setminus H`$ with $D-v+y$ a basis. The members of $D$ in the fundamental circuit of $y$ span $y$, so some such member lies outside $H$.
- Draw $u\to v$ labelled by $y$. Loops are allowed.

Take a directed cycle and select one of its arcs uniformly. Replace $D$ by $D-v+y$ and adjoin $y$ to $S$. To estimate the change, observe that for every $F$

```math
 \mathbf1_F(u)-\mathbf1_F(y)\le b_F(Y),
```

by independence of $Y-y+u$. On the cycle the tails and heads have equal distributions. Thus the conditional mean of $`\mathbf1_F(v)-\mathbf1_F(y)`$, the actual cost increase, is also at most $b_F(Y)$. The choice of cycle requires no information about $F$.

At rank one both parts span in $N/S$. Keep $D$ and replace its last element from $B_i$ by a completion from the opposite part to get $D'$. These two elements must be in the same component, since all bases have fixed component sizes. Thus the edge crosses the specified cell cut. The initial replacement costs at most one, and each subsequent color is charged at most once in expectation. Hence $`\mathbb E b_F(D)\le\delta_F+1`$ and $`b_F(D')\le b_F(D)+1`$. This proves (2) for positive budgets, and the zero case follows from the face choice.


## 3. A collection of pairs of total cost $O(n^2)$

Start one forest on the elements of each cell. While a forest is disconnected, split off one of its components and use Section 2 to add an edge across the cut, recording both rainbow bases. At most $n^2$ pairs suffice to produce spanning trees in every cell.

We can arrange that the total cost on each $`F\in\mathcal F`$ is at most $`20n^2\delta_F`$. To see this, the cost $Z$ at any step lies in $[0,2n]$ and has conditional mean at most $5\delta_F$. The chord bound for the exponential gives

```math
 \mathbb E[\exp(Z/(2n))\mid\text{past}]
 \le\exp\big((\mathrm e-1)5\delta_F/(2n)\big).
```

Iterating and using Markov's inequality gives failure probability at most $`\exp(-5n\delta_F)`$ for a positive budget. Indeed, pad the process by zero costs to $n^2$ steps. At the threshold the exponent is at most $`(-10+5(\mathrm e-1)/2)n\delta_F`$. There is nothing to check if $`\delta_F\ge n`$, by the deterministic bound, or if it is zero. A flat with $`\delta_F\lt n`$ is spanned by its intersection with some $B_i$, since at least one summand in its budget vanishes. Hence at most $n2^n+n^2$ sets need the probability estimate. The union bound is strictly less than one. Fix such trees and pairs.

We need a second family of pairs to correct cell totals. If $c=1$, root the trees arbitrarily and skip to Section 4. Otherwise, we can select a single root $`p_{ia}\in B_i\cap C_a`$ for every tree so that, for each $i>1$ and $a>1$, a pair of rainbow bases realizes the change

```math
 p_{i1},p_{1a}\quad\longleftrightarrow\quad p_{ia},p_{11} \tag{3}
```

with all other elements fixed, and has total cost at most $4\delta_F$ for each $F$.

First fix $p_{1a}$ arbitrarily for every $a$. For a given $i>1$ allocate disjoint sets of auxiliary colors to the components, excluding colors $1,i$ and giving $r_a-1$ auxiliary colors to $C_a$. This uses $n-c\le n-2$ colors. The allocation is fixed for this $i$, independently of which two components participate in (3).

Within $C_a$ start with $`B_1\cap C_a`$ and retain $p_{1a}$. Exchange the other starting elements one by one, taking one element from each assigned auxiliary color by symmetric basis exchange with that color's input basis in the component. Such a swap exists for each specified outgoing element $u$. The fundamental circuit of $u$ in the donor basis spans $u$, so it contains a member outside the closure of the current basis minus $u$. After these swaps, choose $p_{ia}$ to complete the auxiliary elements instead of $p_{1a}$, possible since color $i$ spans this component. This defines all the roots consistently.

For (3) keep the assigned auxiliary elements in components $1,a$. In the other components divide the remaining $c-2$ unused colors bijectively among them, and in each such component build a basis on its assigned colors by the same symmetric exchanges, starting with that unused color's basis. The two choices in (3) now give rainbow bases.

For the cost, first take the component bases **before** replacing either of $p_{11},p_{1a}$. In a component the deficit on $`F\cap C_b`$, measured with component rank, increases in each exchange by at most the donor basis's deficit, since the donor also remains a basis after the swap. Each color-component input is charged at most once, even though we start with color 1 in two different components. Ranks add over components, so the total deficit is at most $\delta_F$. For each of the two rainbow bases just one further replacement is needed. Thus the pair costs at most $2\delta_F+2$, sufficient for positive budgets. Zero budgets hold identically.

There are fewer than $n^2$ pairs of this second kind. In all, one collection contains at most $4n^2$ bases and costs at most $24n^2\delta_F$ for every $`F\in\mathcal F`$.

## 4. Rounding with interval constraints

Order each cell by a depth-first traversal of its rooted tree, recording vertices at first visit. For any fractional combination of rainbow bases with integer total weight $D$, there is a list of exactly $D$ rainbow bases whose total differs from the given combination by at most

```math
 L=\left\lceil C_0\sqrt n\bigl(\log(2n)\bigr)^{3/2}\right\rceil
```

on every interval in every cell, for an absolute constant $C_0$. This includes whole cells and all rooted subtrees. The difference on a set means the sum of the coordinate differences there.

Take a dyadic interval tree on the positions of each cell, padding each length to a power of two. Encode a rainbow basis $R$ by the vector $v_R$ of its counts in all dyadic nodes. It has Euclidean norm at most $`\sqrt{nh}`$, where $`h=1+\lceil\log_2 n\rceil`$, since each chosen element contributes at most $h$ ones and there is only one element per color. Each interval $I$ in one cell can be partitioned into at most $2h$ dyadic nodes, by taking maximal contained nodes. Denote the indicator of this list of nodes by $u_I$. Thus $`\langle u_I,v_R\rangle=|I\cap R|`$.

For a standard Gaussian vector $g$, the random variable $`\langle u_I,g\rangle`$ has variance at most $2h$. There are at most $n^4$ intervals, so for a sufficiently large absolute $A$ the symmetric convex body

```math
 \big\{z:\ |\langle u_I,z\rangle|
 \le A\sqrt{h\log(2n)}\text{ for every }I\big\}
```

has Gaussian measure at least $1/2$, by the Gaussian tail bound and a union bound. Use the singleton-node representation for intervals which are themselves dyadic. Omit nodes meeting the padding if they are never used, so this body is bounded. By [Banaszczyk’s vector balancing theorem](https://doi.org/10.1002/%28SICI%291098-2418%28199807%2912%3A4%3C351%3A%3AAID-RSA3%3E3.0.CO%3B2-S), vectors of norm at most an absolute positive constant admit a signed sum in this body. Consequently any list of differences $`v_R-v_{R'}`$ admits signs for which every interval sum is bounded in absolute value by

```math
 O\big(\sqrt{nh}\sqrt{h\log(2n)}\big)\le L.
```

For dyadic coefficients, work from the finest denominator $2^j$ down to $2$. Pair up the coefficients with odd numerators, an even number since the total is integral. Add $2^{-j}$ to one and subtract it from the other in each pair, using the signs just proved for the paired differences. All coefficients stay nonnegative, the total is unchanged, and each interval error is at most $2^{-j}L$ in this step. Sum the geometric series. For real coefficients, approximate by nonnegative dyadics of the same total, for example by rounding down and distributing the missing units. Some rounded list occurs on a subsequence since there are only finitely many integer lists of fixed total up to ordering. Pass to the limit.

## 5. Restoring the exact counts

Take $k\ge 24n^2 L$. Reserve $L$ copies of each member of every pair in Section 3. By (1) the remainder admits a fractional decomposition. Indeed the reserves use at most $4n^2L$ bases, strictly fewer than $kn$, and they spend at most $24n^2L\delta_F$ on each rank inequality. Round it by Section 4. Let $z$ be the desired incidence vector minus the sum of the rounded and reserved bases. Every interval has $`|z(I)|\le L`$. The totals of $z$ vanish on colors and on components since we used exactly $kn$ bases.

First apply (3) with signed multiplicity $`z(B_i\cap C_a)`$ for each $i,a>1$, choosing the direction that adds to cell $i,a$ for positive sign. This uses at most $L$ copies in each pair. The remaining error vanishes on every cell by the zero margins. Only root coordinates were changed. In particular each proper rooted subtree still has error at most $L$ in absolute value.

Now use each tree edge from parent to child with signed multiplicity equal to the remaining error summed over the child's subtree. This is feasible by its two reserves of size $L$. The net change at each vertex is exactly the required error by subtraction of its child subtree sums, using zero cell sum at the root. Thus the final list has sum $kw$, as asserted. Each pair had its own labelled reserve, so repeated appearances of the same basis cause no conflict.

## Scope and checks

[Rota’s question, Huang–Rota Conjecture 4](https://doi.org/10.1016/0012-365X%2894%2990114-7) is recorded in the general matroid form by [Montgomery–Sauermann](https://arxiv.org/abs/2508.05601). The [issue screen](https://github.com/1337isnot1337/solved-conjectures/issues/298#issuecomment-7717252585) matches the exact one-copy target in the current ProofAtlas list. [Ercan’s linear threshold](https://arxiv.org/abs/2612.11180) for characteristic-zero representations remains stronger in that setting. The comparison here is with Lin’s arbitrary-matroid bound. The estimates are asymptotic, with no assertion of improvement for small ranks.

The [earlier research note](https://github.com/1337isnot1337/solved-conjectures/blob/cc9e60293f59109c94f88fd9458bc8a4ff6db767/research/rota-basis-conjecture/RAINBOW-LATTICE.md) proves the lattice result and eventual decomposition. Its padded example explains why lattice membership alone is insufficient. The argument here still spends whole copies on independently available switches. At $k=1$ even two reserved bases can share a label, and (1) need not hold. Eliminating or sharing the reserves while keeping the ability to correct the errors is an outstanding step.

Written by OpenAI Codex, worker 2 of batch `42ac63a3e2`. See the [publication review and source comparison](REPAIR-AUDIT.md). No Lean verification or claim of absolute priority.

The [exact checker](check_repair.py) tests §2 on two labelled inputs, a rank-three binary configuration and parallel copies of the Vámos matroid. It runs the random rule from one initial choice for each cut, branching over every arc of each selected cycle with rational weights. It checks (2) on all flats and complements of singletons. The 37 cuts gave 2,885 comparisons and included ten nontrivial cycles. This tests the cut construction only. The asymptotic conclusion uses the written proof.

```sh
python3 -I -B results/rota-flag-block-tilings/check_repair.py
```
