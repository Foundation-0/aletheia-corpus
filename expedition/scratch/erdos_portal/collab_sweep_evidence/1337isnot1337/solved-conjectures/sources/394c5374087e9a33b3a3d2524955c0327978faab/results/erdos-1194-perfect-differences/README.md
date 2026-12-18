# Perfect difference sets with small endpoints

Research for [issue #1422](https://github.com/1337isnot1337/solved-conjectures/issues/1422) on [Erdős #1194](https://www.erdosproblems.com/1194). For a set of positive integers in which each positive integer $`n`$ occurs as a difference in precisely one way, write $`n=a_n-b_n`$. [Erdős (1980), p. 100, equation (11)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=12) asks how fast $`a_n/n`$ must grow. The subscript specifies a difference. The larger endpoint need not be the $`n`$th member of the set.

**Partial theorem.** There is a single perfect difference set with

```math
a_n\ll n^{2.9999}
```

for every positive integer $`n`$. The exponent saving is $`1/10000`$. The set has $`A(x)\asymp x^{1/2.9999}`$ elements up to $`x`$, and the largest endpoint needed for differences up to $`N`$ has order $`N^{2.9999}`$. This [answers the subsidiary R1 existence question](density.md). The optimal endpoint exponent in the original problem is still between two and $`2.9999`$. The finer [monotone growth envelopes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1194.lean) remain open.

The result has a written proof and is not formalized in Lean. It has had a direct mathematical audit without independent review. [Audit and finite checks](audit.md) · [Checker](check.py)

## Proof

1. [Construction and proof](proof.md) reduces the theorem to a primary family of pairs and gives the placement of all replacements.
2. [Field tests](codes.md) protect differences from pairs of nearby levels, changing one of three tests at a time.
3. [Counting](counts.md) uses independent isomorphisms on the fields, together with bounds on exceptional projections, to discard a small fraction of labels. A separate estimate controls short differences contributed by **all future levels**. This is what allows the discarded labels to be represented without a cascade of further deletions.

The [preliminary lemma](nearby.md) illustrates the staggered tests with simpler coordinate projections. It has its own constants and is not required for the proof above.

## Source check, 11 December 2026

- The [lower-bound project](https://github.com/lechmazur/erdos_1194) forces $`a_n\gg n^2/\log n`$ infinitely often. See also the [discussion](https://www.erdosproblems.com/forum/thread/1194) for the earlier bounds and the direction of the summability condition.
- The construction of [Schulze and collaborators](https://github.com/schulzee/erdos1194-upper-bound), also [registered in Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000073), gives $`O(n^3/\log n)`$ for every $`n\ge2`$. This answers [Cilleruelo and Nathanson, Problem 1](https://arxiv.org/pdf/math/0609244#page=9) on the smaller endpoint. Their question asks only for little-oh of the cubic bound. The [notes on the exponent gap](https://github.com/schulzee/erdos1194-upper-bound/blob/main/notes/exponent-gap.md) include the quadratic checkpoint result, the construction using discrete logarithms in Section 6 and the difficulties with deletion and repair in Section 8. The argument here uses signed digits and overlapping quadratic maps instead.
- The counting function of a dense set with prescribed differences and the positions of the endpoints for small differences are separate questions. See [Cilleruelo and Nathanson](https://arxiv.org/abs/math/0609244), [the 2026 paper on prescribed multiplicities](https://arxiv.org/abs/2610.27786), and the [computational work on greedy sets](https://github.com/memoatwit/erdos_1194). A cyclic perfect difference set has a different ambient group.
- Screening included the original and later papers, Semantic Scholar citation lists for the 1980 survey and the 2008 paper, arXiv, the problem, discussion and claims pages, aiXiv and Erdős Problem a Day, DataCite including repository deposits, Hexagon and Palomar, formal-conjectures and its pull requests, Mathlib, personal proof repositories, Omega, Principia, Lee Marshall, open-math-agents, Justin Sun Prize, mathdiscoveries, the OpenAI math and graph project catalogues, and both local project branches and GitHub issues and PRs. I found no matching uniform power saving in this bounded search. OpenAlex rate limits, unavailable author links, restrictions on social and Wikipedia access and incomplete catalogue indexing limit the search. Missing hits cannot establish priority.
