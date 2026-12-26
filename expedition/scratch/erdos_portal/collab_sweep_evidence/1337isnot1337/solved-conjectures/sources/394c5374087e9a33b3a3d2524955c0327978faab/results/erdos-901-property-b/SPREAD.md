# Spreading the contacts across the ground set

[Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607) · [Single-center proof](DENSE-CONTACTS.md) · [Simultaneous choices](CROSS-CENTERS.md) · [Finite checks](check_spread.py)

For the [Erdős–Lovász Property B problem](https://www.erdosproblems.com/901),
the [simultaneous arrays](CROSS-CENTERS.md) give distinct edges across
centers, but could in principle reuse the same few vertices for every
contact. We can spread the contacts out while keeping the agreement
on exact intersections **inside the chosen set of centers**. The method
is to color a prescribed set of vertices with equal numbers of each sign,
then apply the previous restriction on the other vertices.

## Theorem

Use the [hypotheses and notation of the cross-center theorem](CROSS-CENTERS.md#statement).
In particular $H$ has no proper two-coloring, every edge has size $n$,
$`|H|\le2^n n^\alpha`$, $`1/2\le\alpha\le1`$, $`b\ge0`$,
$`\eta,\theta,\beta>0`$ and $`(3\alpha+b)\theta+\beta\lt1`$.

For sufficiently large $n$, all three conclusions about the arrays hold
simultaneously with the following bounds.

```math
 |X|\ge 2^n/n^{\alpha+b+1+\eta},\qquad
 \max_v\left|\{e\in X:v\text{ belongs to a row contact at }e\}\right|
       \le C |X|\frac{\log n}{n}.                                      \tag{1}
```

Here and below constants depend only on fixed parameters. Explicitly,
each center has $`\lfloor cn\rfloor`$ pairwise disjoint contacts of
one common size $`a\le\lfloor3\alpha\rfloor`$, each with
$`\lceil n^b\rceil`$ neighbors. All these neighbors are distinct, lie
outside $X$, and meet their own center in exactly the prescribed contact.
For every selection of at most $`\lfloor\theta n/\log_2 n\rfloor`$
entries at one center, at least $`2^{\beta n}`$ other members of $X$
agree with that center on all the exact intersections. The bound (1)
counts the use of a vertex in the **contacts**, not its degree in $H$.

Consequently, deleting any $`o(n^2/\log n)`$ vertices from consideration
as contact points still leaves all but $`o(|X|)`$ centers with at least
half their rows intact. Indeed the total number of rows touched is
$`o(n|X|)`$ by disjointness of the rows at each center and (1).
The arrays were fixed before the deletion set was specified.

## 1. Avoiding a prescribed set

Fix a small parameter $`0\lt\zeta\lt1`$. We show that the
[single-center theorem](DENSE-CONTACTS.md#theorem) with parameter
$`\zeta`$ in place of $`\eta`$ holds with **all contacts avoiding**
any given set $W$ of at most $`\kappa n^2/\log n`$ vertices, for a
sufficiently small constant $`\kappa>0`$. All bounds are uniform over
such $W$. The centers and collections can depend on $W$.

Retain $`d,\gamma,P,p`$ from [Section 1](DENSE-CONTACTS.md#1-random-partial-coloring)
of that proof, and set $`k=\lceil32/\zeta\rceil`$. Enlarge $W$ with
dummy vertices to an even size $m$, the least even integer at least
$`\max\{|W|,4(k+1)n\}`$. Give the enlarged set a uniformly random
balanced coloring. Off it use the original independent partial coloring,
leaving each point free with probability $p$.

### Two bounds for the balanced draw

For any $`s\le(k+1)n`$ specified positions and specified signs there
the probability is at most $`2\cdot2^{-s}`$. Indeed, for $j$ plus signs it
equals

```math
            \frac{(m/2)_j(m/2)_{s-j}}{(m)_s},
```

where the parentheses denote falling factorials. Moving one sign from
the majority to the minority increases or preserves this probability.
At the maximum its ratio to $`2^{-s}`$ is

```math
       \prod_{i=0}^{\lfloor s/2\rfloor-1}
               \frac{m-2i}{m-2i-1}
       \le \exp\left(\frac{s}{2(m-s)}\right)\lt2 .
```

For odd $s$ the last sign after an equal split has probability one half.
If all specified signs agree we instead have the sharper bound

```math
   \frac{(m/2)_s}{(m)_s}
       =2^{-s}\prod_{i=0}^{s-1}\left(1-\frac{i}{m-i}\right)
       \le 2^{-s}\exp\left(-\frac{s(s-1)}{2m}\right).                  \tag{2}
```

### Survival and the free set

Choose $`0\lt\rho\lt\gamma/(4P)`$ and then
$`\kappa=\rho^2/128`$. For large $n$ we have
$`m\le2\kappa n^2/\log n`$. With probability tending to one, no
copy on an edge meeting $W$ in at least $`\rho n`$ vertices is live.
Indeed (2) bounds its survival probability by
$`2^{-n}n^P n^{-16}`$ or less. We call the other edges eligible.

For eligible edges with $s$ vertices in $W$, the probability of a live
copy is at most $`2^{-n}n^P`$ again by (2). In the lower free-set tail
in [Section 1](DENSE-CONTACTS.md#1-random-partial-coloring),
replace $`(1-p)^n`$ by $`(1-p)^{n-s}`$, and bound the binomial
coefficients with top argument $n$ as before. The power of $n$ before
the truncated sum is now at most $`\alpha-P(1-\rho)\lt-3\gamma/4`$.
Choosing $`\lambda`$ smaller if necessary gives the same free-set
bounds. The upper tail uses the unchanged upper estimate since no
position of $W$ can be free.

Two live opposite copies can have no contact on $W$. For a pair
whose contact avoids $W$, the first balanced-draw bound costs at
most a factor two in the original expectation of $`I_i b_j`$.
Indeed the specified signs on $W$ now cost at most twice the fair
product probability, and the factor from a center position there
under the old law was $`(1+p)/2\ge1/2`$. Thus the large-contact
estimate still gives a total at most $`n^{-\gamma}`$ with probability
tending to one.

### Conditioning and drawing neighbors

At an eligible center $`i=(e,\sigma)`$ use only eligible opposite
copies with contact disjoint from $W$. This retains all the potentially
relevant neighbors on the high probability event above. Define
$`z_j,Z_A,Q_{i,a}`$ exactly as in
[Section 2](DENSE-CONTACTS.md#2-outside-information-and-a-matching-on-the-free-set)
on this restricted list. Condition on the entire balanced draw and all
choices off $`e\setminus W`$, then on center survival when possible.
The free indicators on $`e\setminus W`$ are still independent with
success probability $`2p/(1+p)`$. Only these points can occur in the
saturated sets. Hence the matching estimate, marking and directed
local lemma give the same conclusion that with high probability
some live center has some $Q_{i,a}$.

The outside event and center survival need no longer be independent.
Accordingly define the new weights by

```math
        q_{i,a}=2^n n^{-P}\Pr(I_i=1,\ Q_{i,a}).
```

They lie in $[0,1]$ and directly satisfy (5) of the single-center
proof. Thus the same counting gives the required number of centers
with $`q_{i,a}\ge n^{-2\alpha-2\gamma}`$.

Draw conditional on **both** events defining this weight. For any
$`1\le l\le k`$ specified neighbors with different contacts we have

```math
 \mathbb E\left[I_i\prod_{j=1}^{l} z_j\right]
     \le 2\cdot 2^{-n}n^P 2^{-|\bigcup_{j=1}^{l}(f_j\setminus e)|}.
```

In fact the center and neighbor exteriors are disjoint. On $W$ at
most $`(k+1)n`$ signs are specified, so the first bound applies
even with signs of both kinds. Off $W$ the original product
calculation applies, with each distinct exterior point costing at
most one half. Dividing by $`2^{-n}n^P q_{i,a}`$ and including
$`n^{\gamma l}`$ for the drawing denominators proves (6) and (7)
of the [drawing argument](DENSE-CONTACTS.md#4-drawing-many-separate-collections-at-the-same-center)
with an extra factor two. That constant does not affect either
little-oh bound there. This proves the claimed avoidance result.

## 2. Combining many rounds

Choose $`0\lt\zeta\lt\min\{1,\eta/4\}`$ so small that
$`(3\alpha+b+\zeta)\theta+\beta\lt1`$, as in the
[cross-center proof](CROSS-CENTERS.md). Use the corresponding
$`\kappa`$ from Section 1. Write

```math
 T=\left\lfloor\frac{\kappa n}{4\log n}\right\rfloor,\qquad
 N=\left\lceil\frac{2^n}{n^{\alpha+b+2+\eta/2}}\right\rceil .
```

We construct $T$ groups of between $N$ and $2N$ centers, each with
its own arrays and agreement witnesses inside the group. The common
size of the row contacts may vary from group to group. Take a single
sufficiently small row constant $c$ for all of them.

At the start of each round let $W$ be the points used in row contacts
at at least $N$ earlier centers. Each earlier center uses at most $n$
such points, so $`|W|\le2Tn\le\kappa n^2/\log n`$. Apply Section 1.
Forbid as centers and as array entries all edges used in either
role earlier. This forbids at most

```math
      2TN(1+n\lceil n^b\rceil)
          =O(2^n n^{-\alpha-\eta/2}/\log n)
          =o(2^n n^{-\alpha-\zeta}) .                                \tag{3}
```

Among at least $`2^n/n^{\alpha+\zeta}`$ available candidates before
the exclusion, we can therefore choose $2N$ unused centers with
the same $a$. Discard the forbidden edges from each neighbor pool
in [Section 1 of the cross-center proof](CROSS-CENTERS.md#1-a-supply-of-rows-that-tolerates-deletions).
The loss (3) is $`o(ML)`$, since $`M\ge n`$,
$`L\ge 2^n/n^{2\alpha+\zeta}`$ and $`\alpha\le1`$.
Indeed the ratio of the bound in (3) to $`ML`$ is at most a constant times $`n^{\alpha-1-\eta/2+\zeta}/\log n`$, which tends to zero even at $`\alpha=1`$. The same holds after adding the forbidden sets of size
$`8Nn^{1+b}`$ used within the current round. The caps persist, and
the drawing argument therefore works with these values of $N,L$.
In the first-deletion count the number of deletions is at most
$`2^{(\beta+(3\alpha+b+\zeta)\theta+o(1))n}=o(N)`$, as required.
This constructs the new group with contacts outside $W$.

Once a point reaches $N$ uses no later group uses it. As a group
contributes at most $2N$, each point has fewer than $3N$ uses.
Keep all groups of the most frequent size $a$. They retain their
own agreement witnesses and give $`|X|\ge TN/d`$, which exceeds
the required size for large $n$. The maximum load is at most
$`3d|X|/T`$, proving (1).

## Limits and checks

The proof does not establish a lower bound of order $`n2^n`$ or a
matching upper bound. In particular, the centers sharing a pattern
may depend on that pattern, and the load bound applies to selected
contacts alone. This is a partial result for
[ProofAtlas 433](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem).
The [original screen](DENSE-CONTACTS.md#scope-and-checks) concerns the
same target. The [audit and two-colorable example](CONTACT-AUDIT.md) explain what the extracted arrays alone can show.

Run `python3 check_spread.py` for finite checks of the balanced laws,
joint weighted survival and the use of the cumulative cutoff. The
checks cover 5,523 sign counts, 15 joint moments and 11,736 batch
transitions.
