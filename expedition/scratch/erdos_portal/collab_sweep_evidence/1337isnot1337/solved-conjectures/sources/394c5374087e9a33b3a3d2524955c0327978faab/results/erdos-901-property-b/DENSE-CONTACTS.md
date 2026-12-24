# Many distinct contacts at one edge of a Property B obstruction

[Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607) · [Earlier neighborhood theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d890a08a62945acdd1987e97d5f49e14d03ca300/research/erdos-901-property-b/CONTACTS.md) · [Exact checks](check_dense_contacts.py)

**Partial result, 14 December 2026.** At a single central edge of a small
non-two-colorable hypergraph, one can find exponentially many separate
collections of neighbors. Within each collection the contacts with the
center are spread out, but the neighbors must overlap away from the center.
In the double-contact case, the collection can include order
$`n^2/\log n`$ distinct pairs while using any one vertex at most
$`\lceil n/\log n\rceil`$ times.

This addresses
[ProofAtlas importance rank 433](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem)
(v36, status correction 5), the asymptotic order of
[the minimum in Erdős 901](https://www.erdosproblems.com/901).
[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2)
suggested order $`n2^n`$. The proof gives necessary conditions and leaves
the order open.

## Theorem

Fix $`1/2\le\alpha\le1`$ and $`0\lt\eta\lt1`$. Write

```math
 d=\lfloor3\alpha\rfloor,\qquad u=n/\log n,\qquad M_a=nu^{a-1}.
```

Here $`\log`$ is natural. Let $H$ be an $n$-uniform family of at most
$`2^n n^\alpha`$ edges, without a proper two-coloring. For all sufficiently
large $n$, there are at least

```math
                 2^n/n^{\alpha+\eta}
```

distinct centers $`e\in H`$ with the following property. There is an integer
$`1\le a\le d`$, possibly depending on $e$, and there are at least

```math
                 2^n/n^{2\alpha+\eta}
```

pairwise disjoint subfamilies of $`H\setminus\{e\}`$ at this center.
Disjointness means that the subfamilies at this center share no **edges**.
Each subfamily $B$ satisfies both assertions below for a constant
$`c=c(\alpha,\eta)>0`$.

1. It has at least $`cM_a`$ members. Their **contacts** $`e\cap f`$,
   for $`f\in B`$, are distinct $a$-sets. Each $r$-subset of $e$,
   $`1\le r\le a`$, lies in at most $`\lceil u^{a-r}\rceil`$ contacts.
2. Write $`U_f=f\setminus e`$. In any list of distinct members
   $`f_1,\dots,f_m`$ of $B$ satisfying

```math
   \left|U_{f_j}\cap\bigcup_{i\lt j}U_{f_i}\right|
         \le (\eta/4)\log_2 n\quad (1\le j\le m),                    \tag{1}
```

   one has $`m\le n^{\alpha+\eta}`$. In fact there is a constant $k$
   such that at most $`n^{k(\alpha+\eta/2)}`$ ordered lists of length
   $k$ satisfy (1).

For $`\alpha\lt2/3`$ only the singleton alternative is possible.
For $`2/3\le\alpha\lt1`$ there are either order $n$ singleton contacts
or order $`n^2/\log n`$ double contacts. At $`\alpha=1`$ a third
alternative allows order $`n^3/(\log n)^2`$ triple contacts.
Assertion 2 is useful when $`\alpha+\eta\lt a`$.

### Consequences

In each subfamily, greedily taking disjoint contacts gives a linear
number of them. Each choice costs at most $`a\lceil u^{a-1}\rceil`$
contacts. Moreover any deletion of at most $`cn/4`$ vertices of the
center leaves at least $`cM_a/2`$ contacts intact. All the subfamilies
can withstand the same deletion.

When $`\alpha+\eta\lt a`$, all but $`n^{\alpha+\eta}`$ members of
each $B$ meet the union of fewer than $k$ members of $B$ in more than
$`(\eta/4)\log_2 n`$ points **outside** $e$. Otherwise one can build
the lists in (1) one entry at a time with at least
$`n^{\alpha+\eta}-k`$ choices each time. This would exceed the list bound.

## 1. Random partial coloring

Use natural logarithms unless indicated otherwise. Choose

```math
 \gamma=\min\{\eta/16,(d+1-3\alpha)/8\},\qquad
 P=\alpha+\gamma,\qquad p=P\log n/n.
```

Independently at each vertex leave it free with probability $p$ and
otherwise give it a fair sign. For each edge take two copies $`i=(e,\sigma)`$.
A copy forbids the constant sign $`\sigma`$ on that edge. Let $I_i$ indicate
that no assigned vertex contradicts that sign, $V_i$ be its free set,
and $`b_i=I_i2^{-|V_i|}`$. The expected number of live copies is at most
$`2n^{\alpha+P}`$, since $`\Pr(I_i=1)=2^{-n}(1+p)^n`$.

With probability tending to one, every live copy has

```math
              2\lambda\log n\lt |V_i|\le 16\log n                 \tag{2}
```

for a sufficiently small fixed $`\lambda>0`$. Indeed the expected number
at or below the lower cutoff is at most

```math
 2n^\alpha(1-p)^n\sum_{j\le2\lambda\log n}
              \binom nj(2p/(1-p))^j
 \le n^{\alpha-P+2\lambda\log(3\mathrm e P/(2\lambda))+o(1)}.
```

Use $`\binom nj\le(\mathrm e n/j)^j`$ for $j>0$ and take
$`2\lambda\lt P`$, so the bound on the summands increases up to
the cutoff. Choose $`\lambda`$ so this exponent is negative and
$`\lambda\log 2\lt\gamma/2`$. For the upper tail,
$`\sum_i\mathbb E[I_i2^{|V_i|}]\le2n^{\alpha+3P}`$ suffices.

For opposite copies $`i=(e,\sigma)`$ and $`j=(f,-\sigma)`$ with
$`r=|e\cap f|`$, joint survival requires all $r$ vertices to be free.
Consequently

```math
 \mathbb E[I_i b_j]=
 (p/2)^r ((1+p)/2)^{n-r} 2^{-(n-r)}
 \le 2^{-2n} n^P(2p)^r .
```

Summing over ordered opposite pairs with $r>d$ gives
$`O(n^{2\alpha+P}(2p)^{d+1})=o(n^{-\gamma})`$ by the choice of
$`\gamma`$. With probability tending to one the total is at most
$`n^{-\gamma}`$ in the realized coloring.

## 2. Outside information and a matching on the free set

Fix a center copy $`i=(e,\sigma)`$. For an opposite copy $`j=(f,-\sigma)`$
with $`1\le |e\cap f|\le d`$, set

```math
 z_j=\mathbf 1_{\{\text{assigned signs on }U_f\text{ all equal }-\sigma\}}
                  2^{-|U_f\cap V_j|}.
```

Here and below these weights are relative to the fixed center.
They depend only on choices outside $e$, satisfy $`b_j\le z_j`$,
and have expectation $`2^{-|U_f|}`$. For each contact $A$ of size
between one and $d$, sum the $z_j$ over **exactly** that contact to
get $Z_A$. Call $A$ heavy if $`Z_A\ge n^{-\gamma}`$.

For each $a$ greedily take a maximal collection of heavy $a$-sets
respecting all the caps $`\lceil u^{a-r}\rceil`$ in assertion 1. Fix
the orders in advance. Write $Q_{i,a}$ for the outside event that
this collection has at least $`\delta M_a`$ members, for a sufficiently
small fixed $`\delta>0`$.

Suppose $Q_{i,a}$ fails. For each $`1\le r\le a`$, let
$`\mathcal S_r`$ consist of the $r$-sets on which the cap is attained.
Every heavy $a$-set contains a member of one of these families by
maximality, including the selected sets themselves by the cap at $r=a$.
Double counting gives

```math
 |\mathcal S_r|\le \binom ar\delta M_a/u^{a-r}
             \le 2^d\delta M_r.                                        \tag{3}
```

Conditional on this outside information and $`I_i=1`$, the points
of $e$ independently remain free with probability $`2p/(1+p)`$.
Put $`t=\lceil\lambda\log n/(2d^3)\rceil`$. The probability that
$V_i$ contains $t$ pairwise disjoint members of $`\mathcal S_r`$ is at most

```math
 \frac{(2^d\delta M_r)^t}{t!}(2p)^{rt}
 \le \left(\frac{\mathrm e\,2^d\delta(2P)^r\log n}{t}\right)^t .         \tag{4}
```

Indeed, count unordered matchings before testing survival of their
$rt$ distinct points. The factor $`(\log n)^{1-r}`$ in $M_r$ is
needed here. Taking $`\delta`$ small makes (4) at most $`n^{-6}`$
simultaneously for $`1\le r\le a\le d`$. Multiply by the probability
of survival of the center and sum over all centers and sizes. Since
$`\alpha+P\lt3`$, with probability tending to one this matching bound
holds for every live center and every $a$ for which $Q_{i,a}$ fails.

For a live center with no $Q_{i,a}$, mark all the vertices in a maximal
matching in each $`\mathcal S_r`$ restricted to $V_i$, for each $a$.
Their union $D_i$ has size at most $`d^3(t-1)\le\lambda\log n`$.
It meets every heavy contact contained in $V_i$, because any such
contact contains a saturated set, and that set meets its matching.

## 3. Many centers must have a large collection

Assume the high probability conclusions so far, and suppose no live
center has any $Q_{i,a}$. Give each live $i$ the directed list $N_i$
of live opposite copies whose contacts with it are nonempty and
avoid $D_i$. As the contact of two live opposite copies is entirely
free, its size being at most $d$ would make it light. Hence

```math
 \sum_{j\in N_i} b_j
 \le \left(1+\sum_{a=1}^d\binom{|V_i|}{a}\right)n^{-\gamma}.
```

The initial 1 accounts for all larger contacts by Section 1.
Complete the free vertices with independent fair signs. Write $F_i$
for failure at $i$ and $`x_i=2^{1+|D_i|} b_i`$. By (2) each $x_i$
is less than one for large $n$, and uniformly in $i$,

```math
 \sum_{j\in N_i}x_j\le O((\log n)^d)n^{-\gamma+\lambda\log 2}=o(1).
```

For clarity, the [directed conditioning argument](https://github.com/1337isnot1337/solved-conjectures/blob/d890a08a62945acdd1987e97d5f49e14d03ca300/research/erdos-901-property-b/CONTACTS.md#5-finishing-the-coloring)
applies here with marks chosen **after** the free set is known.
Given avoidance of any collection of other events off $N_i$, the
conditional probability of $F_i$ is at most $`2^{|D_i|} b_i`$.
Failure requires all marks of $i$ to have sign $`\sigma`$. If this has zero conditional probability the claim follows. Otherwise condition further on these signs, which can only increase the failure probability. Every conditioned opposite copy touching $V_i$ is now avoided because its contact meets the marks.
Fixing signs outside $V_i$, if the all-$`\sigma`$ choice on the
unmarked free points is allowed, every other choice is allowed too,
by monotonicity for same-sign copies. This proves the bound.

Now condition on avoidance of an arbitrary collection of other events,
first handling those off $N_i$. The conditional probability of avoiding
the rest is at least $`\prod_{j\in N_i}(1-x_j)\ge1/2`$, by the chain
rule and induction on the size of the conditioning collection. When
this rest is empty the divisor is one. Thus the conditional failure
probability is at most $x_i$. Positivity at each conditioning size
follows first from the bound at smaller sizes and $`x_i\lt1`$,
starting with probability one for the empty collection. This gives
positive probability of a proper coloring, a contradiction.

It follows that with probability tending to one some live center has
some $Q_{i,a}$. With $`q_{i,a}=\Pr(Q_{i,a})`$, outside independence
and a union bound yield

```math
       \sum_{i,a} q_{i,a}\ge (1-o(1))2^n n^{-P}.                        \tag{5}
```

Pairs with $`q_{i,a}\lt n^{-2\alpha-2\gamma}`$ contribute at most
$`2d\,2^n n^{-\alpha-2\gamma}=o(2^n n^{-P})`$. Since each original
center has only $2d$ pairs and each probability is at most one, this
leaves more than $`2^n/n^{\alpha+\eta}`$ centers above the cutoff.

## 4. Drawing many separate collections at the same center

Fix such a center and a sign and size above the cutoff. Draw the
outside data conditional on $Q_{i,a}$. Independently for each contact
in its selected collection, draw one neighbor with probabilities
$`z_j/Z_A`$. Denote the resulting family by $B_0$. It has at least
$`\delta M_a`$ members and satisfies all caps. For any one neighbor,

```math
 \Pr(f\in B_0)
 \le q_{i,a}^{-1} n^\gamma \mathbb E z_j
 \le n^{2\alpha+3\gamma}2^{a-n}.                                      \tag{6}
```

More generally, for distinct prescribed neighbors with distinct
contacts, the probability they all appear is at most

```math
 q_{i,a}^{-1} n^{\gamma k}
       2^{-|\bigcup_{\ell=1}^k U_{f_\ell}|}.                            \tag{7}
```

Indeed conditional independence of the draws given the outside data
bounds their joint probability there by $`n^{\gamma k}\prod_\ell z_{j_\ell}`$.
Remove the conditioning at cost $`q_{i,a}^{-1}`$. For an outside
vertex appearing $s\ge1$ times, the expected product contribution
is $`(1-p)/2+p2^{-s}\le1/2`$, independently across vertices. This
does not require the outside sets themselves to be disjoint.
Prescribed different neighbors of the same contact have joint
probability zero.

Take $`k=\lceil 32/\eta\rceil`$. Any list satisfying (1) has outside
union size at least $`k(n-a)-k(\eta/4)\log_2 n`$. Summing (7) over
at most $`(2^n n^\alpha)^k`$ lists gives expected count at most

```math
       2^{ak} n^{2\alpha+2\gamma+k(\alpha+\gamma+\eta/4)}
              =o(n^{k(\alpha+\eta/2)}).
```

Thus with probability tending to one the count satisfies assertion 2.
Any ordered subsequence of a list satisfying (1) also satisfies it.
A list longer than $`n^{\alpha+\eta}`$ would by itself supply too many
subsequences of length $k$, by the binomial coefficient lower bound.

Finally forbid all neighbors already used in earlier subfamilies at
this center. Prior to obtaining $`\lceil 2^n/n^{2\alpha+\eta}\rceil`$
subfamilies, at most $`n^a 2^n/n^{2\alpha+\eta}`$ edges are forbidden.
For this arbitrary fixed list, (6) bounds the expected number of
forbidden draws by $`2^a n^{a+3\gamma-\eta}=o(M_a)`$. With positive
probability both the list count is acceptable and fewer than
$`\delta M_a/2`$ draws are forbidden. Keep the others as $B$.
Deletion preserves both the caps and the upper bound on list counts.
Repeat with the enlarged forbidden list. This proves the theorem
with $`c=\delta/2`$.

## Scope and checks

The [earlier result](https://github.com/1337isnot1337/solved-conjectures/blob/d890a08a62945acdd1987e97d5f49e14d03ca300/research/erdos-901-property-b/CONTACTS.md) obtained linearly many disjoint
contacts and a bound on tuples with small pairwise intersections.
It used adaptive exposure before the sparse restriction. Here
the outside weights start on the original family. Saturating subsets
of each contact controls the matching tail, and the bound for any
specified draw permits repeated selection at one center. The argument
does not bound the number of neighbors shared **between** centers.

The [source and prior work audit](AUDIT.md)
and [continuation record](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-7717202150)
describe the scope of the literature check and the distinction from
nonuniform, random and fixed-order problems. The [supplementary audit](CONTACT-AUDIT.md) covers all three contact arguments.

Run `python3 check_dense_contacts.py` here to check the saturation,
matching and weighted drawing inequalities on small finite examples.
The script checks 6,240 capped families, 36 matching bounds and the
conditional distribution for an outside event of probability $43/81$.
These checks do not decide the asymptotic problem.
