# A conditional lemma for the Borel minimax question

This is an auxiliary written observation for the [research question at bf4e0fa6](https://github.com/1337isnot1337/solved-conjectures/blob/bf4e0fa6ec66d4db193f0aba006e951d1f05eaa7/research/steinke-zakynthinou-agnostic-vc/borel-minimax-question.md).
It uses the repository’s [meager-section lemma](https://github.com/1337isnot1337/solved-conjectures/blob/bf4e0fa6ec66d4db193f0aba006e951d1f05eaa7/research/steinke-zakynthinou-agnostic-vc/category-trace-core.md#meager-sections-of-a-vc-family).
No priority claim or Lean verification is made. The full [agnostic VC problem](https://github.com/1337isnot1337/solved-conjectures/issues/240) remains open.

## Countable cover or a sequence with bounded incidences

Let $`R,C`$ be standard Borel spaces, $`W\subseteq R\times C`$ Borel, and
$`W_c=\{r:(r,c)\in W\}`$. Suppose the family of these sections has VC dimension
at most $`t\lt\infty`$, and **in one compatible Polish topology on $R$** every
$`W_c`$ is $`F_\sigma`$ (a countable union of closed sets).

If no countable family of $`W_c`$ covers $R$, there exists a sequence
$`(r_i)_{i\ge1}`$ in $R$ such that

```math
\forall c\in C,\qquad \lvert\{i:r_i\in W_c\}\rvert\le t.
```

In particular, for every $`k\ge1`$ the first $`kt+1`$ rows contain a row
outside any given union of $k$ sections. For $`k=1`$ this gives the second
alternative in the research question with a finite list.

**Proof.** Let $U$ be the union of the members of a countable topological
basis that admit a countable cover by sections. Then $U$ itself admits a
countable cover, so $`K=R\setminus U`$ is nonempty, closed and Polish.
Every closed subset $F$ of $K$ contained in a single $`W_c`$ has empty
interior relative to $K$. Otherwise some basic open $V$ has
$`\varnothing\ne V\cap K\subseteq F`$, and $`V\subseteq U\cup W_c`$ puts
$V$ in the union defining $U$, a contradiction. Hence $`W_c\cap K`$ is
meager in $K$ by the $`F_\sigma`$ assumption.

Apply the linked meager-section lemma on $`C\times K`$ to the transposed
restriction of $W$, with $`m=t+1`$. Restriction cannot increase the VC
dimension. The set of $m$-tuples in $`K^m`$ contained in a common section is
meager. Its pullback to $`K^{\mathbb N}`$ along any projection onto $m$
distinct indices is meager because the projection is continuous and open.
A sequence outside the countable union of these pullbacks exists by Baire
category and has the claimed bound. Repetitions are allowed, so isolated
points cause no exception. The prefix claim follows by counting indices.

**Sharpness.** On $`R=[0,1]`$ let columns be increasing tuples of at most
$t$ distinct points, including the empty tuple, with membership as payoff.
These are standard Borel parameters with closed sections of VC dimension
$t$, and countably many cover at most countably many points. Any $`kt`$ rows
can be covered by $k$ such columns by splitting them into groups of size
at most $t$. Thus $`kt+1`$ cannot be reduced.

## A fixed partial vote

Take a jointly Borel binary evaluation on proper names $H$ and features
$X$, both standard Borel, with finite primal VC dimension $d$. Fix a
Borel vote $`b:D\to\{0,1\}`$ on a Borel $`D\subseteq X`$. Suppose the
disagreement sets $`W_x=\{h:h(x)\ne b(x)\}`$ for $`x\in D`$ are all
$`F_\sigma`$ in one compatible Polish topology on $H$. Their dimension $t$
is finite. Indeed, on any finite list of hypotheses the possible
disagreement patterns are evaluation patterns or their complements.
The dual VC bound and Sauer’s lemma give polynomial growth, as in the
[trace-core argument](https://github.com/1337isnot1337/solved-conjectures/blob/bf4e0fa6ec66d4db193f0aba006e951d1f05eaa7/research/steinke-zakynthinou-agnostic-vc/category-trace-core.md#application-to-hypothesis-classes).

Either a countable test set in $D$ witnesses disagreement for every proper
name, or a **single sequence** of proper names works for all arities.
For each $`k\ge1`$ and each tuple in $`D^k`$, one of its first $`kt+1`$ names
realizes the vote on the whole tuple. This follows by applying the lemma
to single features and taking the union of their disagreement sets.
The sharpness example also has this interpretation with vote zero.

The construction is pointwise in the payoff. It gives no universally
measurable choice of covers or sequences as votes vary. The argument
does not remove the common-topology assumption, close the dimension
descent, or supply an iid conditional mutual information bound.
