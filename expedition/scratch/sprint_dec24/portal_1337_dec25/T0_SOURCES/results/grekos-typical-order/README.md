# Grekos's typical order after one deletion

**Theorem.** $`S(3)=5`$.

Let $`A`$ be a set of integers bounded below. Write $`hA`$ for sums of exactly $`h`$ elements, allowing repetitions. Write $`G(A)`$ for the least positive $`h`$ for which $`hA`$ contains all sufficiently large integers, or infinity if no such order exists.

[Grekos, Sections 5 and 6](https://doi.org/10.5281/zenodo.8346384) asks for the value of

```math
S(3)=\max_{G(A)\le3}\ \limsup_{\substack{a\to\infty\\a\in A}}G(A\setminus\{a\}).
```

The reported range was four through six. The limit superior asks what can happen **infinitely often in one basis**, removing just one element at a time.

* **Upper bound.** In any such basis, at most two elements have deletion order greater than five. The [proof](upper.md) compares missing sums for two different deletions, then uses a third bad element to force incompatible pair equalities. The two-element bound is sharp for general infinite abelian groups.
* **Lower bound.** We [construct a basis](lower.md) of least order three with infinitely many elements whose separate deletion destroys order four. Hence infinitely many of these deletions have order exactly five. The construction requires pair uniqueness only at selected elements. This leaves room for many representations of other pair sums, which let us [change moduli](pairs.md) while maintaining coverage. A finite family of [prescribed sums](gap.md) then makes each required gap. The [coefficient check](finite.md) proves the extra elements do not fill the gap.

This also distinguishes the typical order at three from the worst order after a **single** regular deletion, which is seven. The lower construction makes no assertion about deleting every element of the basis or about simultaneous minimality at orders three and four.

The [sources, proof review and finite checks](REVIEW.md) document the search and validation. This is a self-reviewed written proof without independent review. [Issue 1575](https://github.com/1337isnot1337/solved-conjectures/issues/1575) records the question and literature search. Related work includes [Lambert, Lê and Plagne](https://home.olemiss.edu/~leth/papers/additive_bases.pdf), [Bienvenu, Girard and Lê](https://arxiv.org/pdf/2002.03919), and the recent constructions for [Erdős 881](https://www.erdosproblems.com/881).

**Lean status:** full. $`S(3)=5`$ for subsets of $`\mathbb N`$ is formalized in Lean as `GrekosTypicalOrder.S_three_eq_five` ([`GapDone.lean`](../../lean/Conjectures/GrekosTypicalOrder/GapDone.lean)), including the lower-bound construction, with no assumed theorem and only the standard axioms. The reduction from integer sets bounded below to subsets of $`\mathbb N`$ and the extension to infinite abelian groups are not formalized. See the [formalization scope](FORMALIZATION.md).
