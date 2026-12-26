# Erdős–Lovász Property B problem

**Partial result.** For sufficiently large $n$, every $n$-uniform hypergraph without a proper two-coloring has more than $`10^{-12}\,2^n\sqrt{n/\log\log n}`$ edges. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED.md) uses a capped second moment in a random ordering. [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED-AUDIT.md)

A small obstruction to two-coloring must contain a large family in which we can mark a fixed fraction of each edge. Within one edge, **every** subset of the marked vertices of a specified size must occur together in exponentially many edges of this family.

**Lean status:** partial. The internal codegree theorem is formalized; the new lower bound and the exact-intersection theorems have written proofs only. [Lean scope](FORMALIZATION.md)

[Proof](CODEGREES.md) · [Sources and audit](AUDIT.md) · [Finite checks](check_codegrees.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

## The question

[Erdős Problem 901](https://www.erdosproblems.com/901) asks for the order of the minimum number $m(n)$ of edges in an $n$-uniform hypergraph of chromatic number three. This is also the minimum for failure of Property B, the existence of a coloring with two colors in which no edge is monochromatic. Indeed in an edge-minimal obstruction one can delete an edge, two-color the remainder and use a third color on one vertex of the deleted edge, for $`n\ge2`$.

[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) suggested order $`n2^n`$. The order remains open.

## Lower bound on the number of edges

The [capped second moment proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CAPPED.md) gives

```math
 m(n)>10^{-12}\,2^n\sqrt{\frac{n}{\log\log n}}
```

for all sufficiently large $n$. Relative to the [Radhakrishnan–Srinivasan bound](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2), this improves the order of the lower estimate by a factor $`\sqrt{\log n/\log\log n}`$. The small constant is chosen for the proof.

Expose vertices of high conditional degree during a random greedy coloring. For a possible failing edge, integrate over the unexamined ranks on that edge and then draw them again independently. These fresh ranks complete many early edges meeting the failing edge in just one vertex. Counting how many early edges disappear when one vertex is removed bounds the probability of this event across all rank thresholds.

## What the codegree theorem forces

Suppose a family without Property B has at most $`2^n n^\alpha`$ edges for fixed $`\alpha\ge0`$. Fix $`0\lt\beta\lt1`$ and set $`a=1/(2-\beta)`$. For all sufficiently large $n$ there is a subfamily $J$ with at least $`2^n/(1024 n^a)`$ edges. In each edge of $J$ we can choose $`\lfloor\beta n\rfloor`$ vertices such that every $`\lfloor cn/\log_2 n\rfloor`$ of the chosen vertices occur together in at least

```math
 2^{(1-\beta-c(\alpha+a)-o(1))n}
```

edges of $J$. Here $c$ is any fixed positive constant below $`(1-\beta)/(\alpha+a)`$. The [ordered statement](CODEGREES.md#a-finite-form-with-ordered-prefixes) controls every prefix of the chosen list.

For example, if $`|H|\le n2^n`$, take $`\beta=1/2`$ and $`c=1/5`$. Every subset of the indicated size among the chosen vertices then lies in at least $`2^{(1/6-o(1))n}`$ edges of $J$.

The proof deletes edges without the required internal degrees, then colors vertices with high conditional loads. Counting a witness at the step revealing its last vertex controls how much weight the discarded edges can have. A random ordering and the local lemma complete the coloring if the surviving family is too small.

## Exact intersections at many edges

Suppose there are at most $`n2^n`$ edges and no proper two-coloring.
For large $n$ one can choose exponentially many edges as centers.
Each center has linearly many disjoint subsets, called contacts, all
of one common size between one and three. For each contact, choose
$n$ other edges that meet the center in exactly that contact.
No chosen neighbor appears twice, even at different centers.

Take **any** $`\lfloor n/(8\log_2 n)\rfloor`$ of the chosen neighbors
at one center. At least $`2^{n/3}`$ other selected centers meet every
one of those neighbors in exactly the same subset. The selection can
also make each vertex a contact point at only an $`O((\log n)/n)`$
fraction of centers. These assertions use the parameters
$`\alpha=b=1`$, $`\theta=1/8`$ and $`\beta=1/3`$ below.

1. [Many contacts at one center](DENSE-CONTACTS.md) controls both the intersections and overlap away from the center.
2. [Simultaneous choices](CROSS-CENTERS.md) gives distinct neighbors and agreement among the centers.
3. [Spreading the contacts](SPREAD.md) limits how often a vertex is used.
4. [Audit and two-colorable example](CONTACT-AUDIT.md) shows why finding these arrays alone cannot settle [ProofAtlas 433](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem).

If you use the result, please credit the authors of the original problem and Cinna Davis’s project, and cite [itsdavis.com](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-901-property-b/CODEGREES.md). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
