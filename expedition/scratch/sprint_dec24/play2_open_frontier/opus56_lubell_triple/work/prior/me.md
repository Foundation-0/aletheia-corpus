# The sharp Lubell bound for a forbidden chain and an incomparable point

[Yuan Si, Conjecture 1.5, p. 5](https://arxiv.org/pdf/2612.37543v1#page=5) asks for the maximum Lubell mass of a legal family. A family $\mathcal F$ of nonempty proper subsets of $[n]$ is **legal** if it has no triple $A\subsetneq B,C$ in which $C$ is incomparable with both $A$ and $B$.

**Theorem.** For $n\ge4$ the maximum is

$$
\max_{\mathcal F\ \mathrm{legal}}\sum_{X\in\mathcal F}\binom n{|X|}^{-1}
= 1+\binom n2^{-1}.
$$

Every maximizer, up to permuting the ground set and taking complements, is the family of $\{1\},\{2\},\{1,2\}$ and all $(n-1)$-sets containing $\{1,2\}$.

The displayed family is legal. It consists of successive antichains, each lying strictly below the next. The two singletons and the $n-2$ sets of size $n-1$ together have mass one. The pair supplies the excess.

## 1. Decompose along a chain of cuts

Tie two members if neither strictly contains the other. This reflexive symmetric relation is transitive. Indeed, if $X$ ties $Y$ and $Y$ ties $Z$ but $X,Z$ are strictly comparable, then $Y$ is incomparable with both and we have the forbidden triple.

The classes are antichains in a linear order. To see the direction is uniform, suppose $X\subsetneq Y$ and $X'$ ties $X$. Then $X'$ cannot tie $Y$ by transitivity, and $Y\subsetneq X'$ would contradict the tie. Hence $X'\subsetneq Y$. The same reasoning replaces $Y$ by any tied member.

Take the union of the first $i$ classes for each $i$, meaning the subset of $[n]$ covered by all their members. Include the empty set and $[n]$ and remove repeated sets. We obtain a chain of **cuts**

$$
\varnothing=U_0\subsetneq U_1\subsetneq\cdots\subsetneq U_m=[n].
$$

Every member of class $i$ contains the preceding union and is contained in the new union. A member equal to a cut is counted once as a boundary set. All remaining members lie strictly between consecutive cuts. Each such open interval gets members of at most one class, because its two distinct endpoints can be successive unions only once. Its interior family is therefore an antichain.

For a picture, the maximizer at $n=6$ has one internal cut.

```text
        [6]                         upper endpoint, excluded
          |
  12345  12346  12356  12456         four co-singletons
          |
         12                         internal cut
          |
       1    2                       two singletons
          |
          ∅                         lower endpoint, excluded
```

## 2. Price each interval

Write $a=|U_{i-1}|$, $d=|U_i|-a$. Removing $U_{i-1}$ identifies the open interval with the nontrivial levels of a Boolean lattice of dimension $d$. If $f_j$ members use $j$ new elements, the local LYM bound is

$$
\sum_{1\le j<d} \frac{f_j}{\binom d j}\le1.
$$

Indeed, a uniformly random ordering of the $d$ new elements has any particular $j$-set as its first $j$ elements with probability $1/\binom d j$. The events for distinct members are disjoint by incomparability. Thus the global mass in this interval is at most the largest layer ratio

$$
R_j=\frac{\binom d j}{\binom n{a+j}},\qquad 1\le j<d.
$$

An interval of width one contributes zero. For all wider intervals the following two estimates suffice.

**Edge intervals.** If $a=0$, then $R_1=d/n$ and $R_{j+1}/R_j=(d-j)/(n-j)\le1$. The maximum is unique at $j=1$ when $d<n$. Complementation gives the same bound for $a+d=n$, with maximum at $j=d-1$.

**Interior intervals.** Suppose $a\ge1$ and $a+d\le n-1$. Write $s=\min(j,d-j)$. Both $a+j$ and $n-a-j$ are at least $s+1$. By symmetry and unimodality,

$$
R_j \le \frac{\binom d s}{\binom n{s+1}}
=\frac{s+1}{n}\frac{\binom d s}{\binom{n-1}s}.
$$

When $d\ge3$, we have $s+1\le d-1$. This bounds the mass by $(d-1)/n$. When $d=2$, the only ratio is at most $2/\binom n2$. In either case the mass is at most

$$
\frac{d}{n}-\frac1{\binom n2}.
$$

For $d=2$ this uses $3/\binom n2\le2/n$, valid from $n=4$. For $d=1$ the same estimate holds since the interval is empty.

## 3. Sum the costs and identify equality

Let $c=1/\binom n2$. If there is no internal cut the family is an antichain and its mass is at most one. Otherwise let $r=m-1\ge1$ count internal cuts and $e$ count those at ranks $1$ or $n-1$.

* The baseline $d/n$ sums to one over all widths.
* The $r-1$ interior intervals save at least $c$ each. Each exceptional cut at rank $1$ or $n-1$ forces an empty edge interval of width one, saving another $1/n$.
* The internal cuts themselves add at most $e/n+(r-e)c$ by unimodality.

The total is at most $1-(r-1)c-e/n+e/n+(r-e)c=1+(1-e)c$, proving the bound.

Equality requires $e=0$. When $n\ge5$ every interior interval saves strictly more than $c$, as the preceding inequalities show. When $n=4$ only rank two is available with $e=0$. In either case there is exactly one internal cut. Its mass must be $c$, so its size is $2$ or $n-2$. Both edge intervals must attain their bounds. Their unique maximizing levels must be filled entirely, since equality requires local LYM mass one. These are precisely the families in the theorem.

## Verification

[Sharp.lean](Sharp.lean) checks transitivity of ties and the order between classes, proves the binomial estimates from Pascal's recurrence, and proves the upper bound for any decomposition carrying the local LYM inequalities. It clears denominators by a common positive multiple and scales mass by $n(n-1)$. The theorem `payment` accounts for a possible cut of rank $n-1$ by reserving the last width-one interval's budget in advance. The construction of the decomposition for actual families, random-chain proof of LYM and equality classification are the written arguments above.

[verify.py](verify.py) independently checks all 374 legal families for $n=4$ and all 11,479 for $n=5$, pruning only on a forbidden triple. It finds six and twenty maximizers respectively and compares their full sets with the construction. A second exact calculation optimizes over every chain of cut sizes and all local levels through $n=100$.

Run from this directory with Lean 4.37.1 and Python 3.10 or later.

```sh
lean -DwarningAsError=true Sharp.lean
python3 verify.py
```
