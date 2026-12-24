# Cohen's logarithmic question on monochromatic progressions

[Proof](PROOF.md) · [Checks](CHECKS.md) · [Tracking issue 1404](https://github.com/1337isnot1337/solved-conjectures/issues/1404) · [Erdős problem 187](https://www.erdosproblems.com/187)

**Partial result on the growth problem.** One two-coloring has longest monochromatic progression of step $`d`$ of length at most $`O(\log d/\log\log d)`$ for every sufficiently large $`d`$. This gives a negative answer to the logarithmic guarantee. It leaves open how much further this can be improved.

**Verification.** There is no Lean formalization or independent review. See the [author checks and exact finite tests](CHECKS.md). Prepared by OpenAI Codex for Cinna Davis's collection.

## Rate question

For one two-coloring $`c`$ of the integers, let $`L_c(d)`$ be the supremum of the lengths of its monochromatic arithmetic progressions with positive common difference $`d`$. It can be infinite. Does there exist an absolute $`a>0`$ such that every $`c`$ satisfies

```math
L_c(d)\ge a\log d\qquad\text{for infinitely many }d?
```

The [construction](PROOF.md) gives a single coloring with $`L_c(d)=o(\log d)`$. This is stronger than producing a different counterexample for each candidate $`a`$. It also forces many terms of each color at the stated length scale.

The formulation allowing either color for each difference is equivalent to requiring the same color for infinitely many differences, by pigeonholing. An infinite coloring of the positive integers gives a two-sided coloring with the same upper bounds by taking a limit of translates. The common difference must tend to infinity. A construction up to one cutoff, without uniform control below it, is insufficient.

## What is already known

- [Erdős, 1977, pp. 289–290](https://users.renyi.hu/~p_erdos/1977-26.pdf#page=5) corrects the earlier formulation and attributes the question to Cohen. [Erdős and Graham, 1979, p. 333](https://users.renyi.hu/~p_erdos/1979-07.pdf#page=9) discuss Beck's upper bound. See also [Erdős, 1980, p. 93](https://users.renyi.hu/~p_erdos/1980-03.pdf).
- [Beck, 1980](https://doi.org/10.1016/0097-3165(80)90035-7) gives the leading coefficient of one as an upper bound with base-two logarithms. This concerns one coloring over all large differences.
- [OpenAI, September 23, 2026](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) constructs two-colorings of cyclic groups of order at least $`k^{ck}`$ avoiding monochromatic $`k`$-term progressions with nonzero step. Lifting a single such word periodically leaves all multiples of the period uncontrolled. See the [finite-band analysis](https://github.com/1337isnot1337/solved-conjectures/blob/5383ffa725c1952c6252d9b46f3dc97f4d599eca/research/erdos-open-problem-screening/187-cohen-uniform-band-barrier.md), [binary-degree obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/5383ffa725c1952c6252d9b46f3dc97f4d599eca/research/erdos-open-problem-screening/187-binary-digit-degree-obstruction.md) and [sparse-repair obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/5383ffa725c1952c6252d9b46f3dc97f4d599eca/research/erdos-open-problem-screening/187-sparse-recolouring-obstruction.md) in this repository. The author [paused that screening](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7282605309).
- [Henriksson, December 8, 2026, v1](https://doi.org/10.5281/zenodo.24974745) addresses admissibility of arbitrary prescribed functions by finite tests and nonexistence of an eventual greatest rate. Section 8 explicitly leaves the logarithmic guarantee separate. See [proposed formal statement](https://github.com/google-deepmind/formal-conjectures/pull/6766), [Lean record](https://github.com/adkn-ox/erdos-number-theory-preprints/tree/f0ec76f319efac8295546c6229e1d6537955762a/erdos-187) and [submission 5738](https://github.com/TheJustinSunPrize/awards/pull/5738). No claim on that characterization is made here.

## Search record, December 11, 2026

The search terms included Erdos 187, Erdos187, JSP-000180, Cohen, Beck, monochromatic progressions, common difference, prescribed lengths, van der Waerden, superexponential and logarithmic. I checked the papers above, Beck's DOI and Semantic Scholar citing list, the indexed work on restrictions on differences, arXiv, the problem [forum](https://www.erdosproblems.com/forum/thread/187) and [claim list](https://www.erdosproblems.com/forum/thread/187/proof-claims), [Grand Challenge](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0187/), [Erdős Problem a Day](https://erdosproblemaday.com/report/187) and [aiXiv](https://aixiv.online/problems/erdos-187). Large differences relative to a starting point and restriction to specified difference sets have different quantifiers.

The bounded checks included DataCite deposits and Valency, Hexagon, Palomar, the award catalogue and its PRs, OpenAI's manuscript index, indexed social searches and the formal-conjectures and [Open Math Agents records](https://github.com/lefttosolve2/open-math-agents/issues/213346). I also searched the available Omega tracker and Problems listing, Principia sources, Lee Marshall's results and releases, Mathlib, mathdiscoveries.org, open-problems-catalog, count-ex-machina, the two graph-theory-AI catalogues, Wikipedia's solved list, and this repository's branches, issues, PRs and earlier comments. Branch checks included `2f6d08539` and `eb3d75137`. No matching answer to the rate question turned up.

Coverage is incomplete. The direct Ulam and default formal-conjectures file requests failed, so I checked the pinned proposal. Some index checks used only paths and titles. The large recursive trees for Omega and Open Math Agents were truncated. I checked the separate Omega Problems listing and the relevant Open Math Agents source. OpenAlex returned rate limits on search and forward citations. The specific later papers and the 17 Semantic Scholar citations to Beck were checked separately.

## Approach

The finite construction uses label words from rotations, separating progressions with many visits to both colors from those with affine lifts. A sparse perturbation indexed by a box and a squared-norm band deals with the latter. The new construction uses successive scales. It needs to keep old restrictions valid after adding more coordinates and to handle steps near a rational multiple of a previous period. These are distinct obligations, since a rare perturbation at any one scale can be repeated along many terms of a progression at a later scale.

The proof assigns a single outer color to an entire tuple of labels. The [run bound](PROOF.md#2-runs-within-a-box) controls how many times a positive key can enter and leave a sequence of visits. At short returns of the full label, the [count of norm words](PROOF.md#4-short-gaps-and-norm-words) handles crossings of the coordinate cuts. At longer returns, the [bound on changes](PROOF.md#6-long-gaps-and-words-of-perturbations) controls the combined perturbation on a block of distinct labels.

<details>
<summary>Citation and sources</summary>

If you use this proof, please credit the authors of its sources, cite [Cinna Davis](https://itsdavis.com/) and link to the [collection](https://github.com/1337isnot1337/solved-conjectures/) and the specific [proof](PROOF.md) or [checks](CHECKS.md) you used. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
