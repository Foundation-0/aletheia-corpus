# Exact contacts shared by exponentially many centers

[Problem and earlier steps](README.md) · [Single-center theorem](DENSE-CONTACTS.md) · [Exact checks](check_cross_centers.py) · [Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

The [single-center argument](DENSE-CONTACTS.md) allows different centers
to use the same neighbors. Here we select distinct neighbors across the
whole family of centers. Each sufficiently small choice of neighbors at
one center has the very same intersections with exponentially many of the
other selected centers. Those centers in turn have their own sets of
distinct neighbors with the same guarantee.

This is partial progress on the order of the minimum size of a uniform
hypergraph without Property B, [Erdős 901](https://www.erdosproblems.com/901)
and [ProofAtlas 433](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem).

## Statement

Fix $`1/2\le\alpha\le1`$, $`b\ge0`$, $`\eta>0`$ and $`\theta,\beta>0`$ with

```math
                  (3\alpha+b)\theta+\beta\lt1 .
```

Suppose $H$ is an $n$-uniform family with no proper two-coloring and
$`|H|\le2^n n^\alpha`$. For all sufficiently large $n$ there are a set
$X$ of centers in $H$, a common integer $`1\le a\le\lfloor3\alpha\rfloor`$,
and a constant $`c>0`$ depending only on the fixed parameters, with

```math
          |X|\ge 2^n/n^{2\alpha+b+\eta}.
```

For each $`e\in X`$ there is an array of $`\lfloor cn\rfloor`$ rows
with $`\lceil n^b\rceil`$ entries per row satisfying the following.

1. The entries are edges of $`H\setminus X`$. **All** entries across
   **all** arrays are distinct.
2. Each row at $e$ has an $a$-set $A$ in $e$. Every entry $f$ of that
   row satisfies $`e\cap f=A`$. The $a$-sets of different rows there are
   pairwise disjoint.
3. For any set $S$ of at most $`t=\lfloor\theta n/\log_2 n\rfloor`$
   entries from the array at $e$, at least $`2^{\beta n}`$ centers
   $`e'\in X\setminus\{e\}`$ satisfy

```math
                 e'\cap f=e\cap f \qquad(f\in S).                    \tag{1}
```

The entries in $S$ may come from a single row, distinct rows, or any
mixture. The centers witnessing (1) can depend on $S$. In particular,
they contain all the prescribed contacts and avoid everything else in
the union of these entries.

For example, under the proposed scale $`|H|\le n2^n`$, take $b=1$,
$`\theta=1/8`$ and $`\beta=1/3`$. There are linearly many disjoint row
contacts per center with $n$ distinct witnesses each. Prescribing
any $`\lfloor n/(8\log_2 n)\rfloor`$ witnesses leaves at least
$`2^{n/3}`$ other selected centers with exactly the same contacts.

## 1. A supply of rows that tolerates deletions

Choose $`0\lt\zeta\lt\min\{1,\eta\}`$ small enough that
$`(3\alpha+b+\zeta)\theta+\beta\lt1`$. Put

```math
 N=\left\lceil2^n/n^{2\alpha+b+\eta}\right\rceil,\qquad
 L=\left\lceil2^n/n^{2\alpha+\zeta}\right\rceil,\qquad
 u=n/\log n,\qquad M=nu^{a-1}.
```

Here $`\log`$ without a subscript is natural, and $M$ uses the contact
size chosen next. The [single-center theorem](DENSE-CONTACTS.md#theorem)
with parameter $`\zeta`$ gives at least $`2^n/n^{\alpha+\zeta}`$
centers. Choose $2N$ with the same $a$ by pigeonholing. At each take the
union of $L$ collections as in that theorem. This pool consists of
distinct edges at that center, with at least $`c_0 ML`$ members for a
fixed $`c_0>0`$. Each particular contact occurs at most $L$ times and
each point of the center belongs to the contacts of at most
$`2u^{a-1}L`$ members. The pools can overlap one another.

At a fixed center allow an arbitrary forbidden set $F$ of at most
$`8N n^{1+b}`$ edges. Deleting $F$ costs $`o(ML)`$ members because

```math
 \frac{N n^{1+b}}{ML}
       =O\left(n^{\zeta-\eta}/u^{a-1}\right)=o(1).
```

Also discard contacts now represented by fewer than

```math
                 h=c_0 ML/(4n^a)
```

members. This costs at most $`c_0 ML/4`$, leaving at least $`c_0 ML/2`$.
Note that $`h=c_0 L/(4(\log n)^{a-1})`$.

Draw a uniformly random edge of the remaining pool, record its contact
and the list of all remaining edges with that same contact, and remove
every edge whose contact meets the chosen one. Each step removes at most
$`2a u^{a-1}L`$ edges. Thus $`\lfloor cn\rfloor`$ steps are possible with
at least $`c_0 ML/4`$ choices before each, by fixing
$`0\lt c\lt\min\{1,c_0/(8a)\}`$. Earlier removals leave all members
of each new list intact, so its size is at least $h$. From each list
independently sample $`\ell=\lceil n^b\rceil`$ distinct entries uniformly.
Use any ordering for the columns.

## 2. Counting patterns with repeated contacts

A pattern consists of an unordered set of $t$ distinct edges $f$ of
$H$ with a specified $a$-subset $A_f$ of each. A center realizes the
pattern if its intersections with the $f$ are exactly the $A_f$.
A sampled array displays it if it contains those entries and the row
contacts agree. Display implies realization.

Suppose a pattern has $r$ distinct labels $A_f$. Uniformly over centers
and allowed forbidden sets its display probability is at most

```math
              p_r=(Cn/M)^r(\ell/h)^t                               \tag{2}
```

for a fixed $C$. Indeed, at any prescribed step the conditional
probability of a particular contact is at most $`4/(c_0 M)`$. There
are at most $`n^r`$ ways to assign steps to the $r$ labels. Given
the lists, a specified set of $s$ entries from one row appears with
probability at most $`(\ell/h)^s`$ by sampling without replacement.
A request incompatible with any step or any list has probability zero.

There are at most

```math
                 \binom{|H|}{t}\frac{r^t}{r!} n^{ar}                \tag{3}
```

patterns with $r$ labels. Partition the chosen edges into $r$ nonempty
unlabeled blocks of equal contact. For each block the common label must
be contained in its first edge in any fixed ordering. Counting the
label once per block is needed because (2) charges row selection only
once per block.

Summing the probability bounds over *all* patterns gives

```math
\begin{aligned}
 \sum_{r=1}^t \binom{|H|}{t}\frac{r^t}{r!} n^{ar} p_r
 &\le \left(\mathrm e |H|\ell/h\right)^t
          \sum_{r=1}^t\frac{(C n^{a+1}/M)^r}{r!}
 \\ &\le 2^{((3\alpha+b+\zeta)\theta+o(1))n}.
\end{aligned}                                                         \tag{4}
```

For the first bound use $`r\le t`$ and $`t!\ge(t/\mathrm e)^t`$.
For the second, $`|H|\ell/h=O(n^{3\alpha+b+\zeta}(\log n)^{a-1})`$.
The sum is $`2^{o(n)}`$. Indeed $`C n^{a+1}/M=Cn(\log n)^{a-1}`$,
so the summands increase through $t$ for large $n$. The logarithm
of the last is at most $`t\log(\mathrm e Cn(\log n)^{a-1}/t)=o(n)`$.
Equation (4) is a sum of **uniform upper bounds**. We can use a
different center and a different forbidden set for each charge below.

## 3. Keeping the witnesses among the selected centers

Start with the $2N$ centers. Delete a center whenever there exists
an allowed forbidden set $F$ for which no array obtainable in Section 1
at that center has the following property. Every pattern displayed
by the array is realized by at least $`2^{\beta n}`$ **other** centers
still present.

For each deletion use one such $F$ in the random experiment. Every
outcome displays some pattern having fewer than $`2^{\beta n}`$
other realizations at that time. Charge the bound (2) for each such
pattern that can be displayed there. By a union bound the total
charge at this deletion is at least one.

A pattern can be charged at most $`1+\lceil 2^{\beta n}\rceil`$ times.
At its first charge there are at most that many remaining centers
realizing it, and only such centers can charge it later. Consequently
(4) bounds the number of deletions by

```math
            2^{(\beta+(3\alpha+b+\zeta)\theta+o(1))n}=o(N).
```

Let $X$ be the remaining centers, so $`|X|\ge N`$. Process them in
any order. Forbid $X$ itself and every entry of earlier arrays.
This forbids at most $`2N+2Nn\lceil n^b\rceil\le8Nn^{1+b}`$ edges.
By termination there is an array at the present center avoiding
all of them and meeting the realization requirement in $X$.
Making these choices leaves (1) unchanged because realization
depends only on the edges of $X$, independently of their arrays.
Finally every smaller selection extends to a selection of $t$ entries
since $`t=o(n)`$. This proves the theorem.

## Scope and verification

The theorem imposes consistency across centers. It does not guarantee
a common family of witnesses for **every** choice of $S$ at once, or
show that a hypergraph with this structure has a proper two-coloring.
The asymptotic order remains open. The [source and prior-work record](DENSE-CONTACTS.md#scope-and-checks)
applies to the same target. The proof uses the single-center theorem
and the first-deletion count above. The [audit](CONTACT-AUDIT.md) records the internal review and limitations.

Run `python3 check_cross_centers.py` here to enumerate small contact
patterns and check the sampling and deletion inequalities. The test includes 2,520 ordered
arrays, 5,281 display probabilities, 30 pattern bounds and 11,520
first-deletion counts.
