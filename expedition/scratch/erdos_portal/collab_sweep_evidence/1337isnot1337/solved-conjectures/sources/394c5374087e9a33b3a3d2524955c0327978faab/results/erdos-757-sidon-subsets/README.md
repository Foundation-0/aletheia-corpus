# Erdős’s Sidon subset problem

**Partial result.** Suppose every four points of a finite set of $N$ real numbers determine at least five distinct positive distances. Then some subset of at least $95N/174$ points has all unordered pair sums distinct, including the sums of points with themselves.

The [self-similar construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) gives an upper bound of $5/9$, leaving a gap of $5/522$. The sharp value in [Erdős Problem 757](https://www.erdosproblems.com/757) remains open.

Make each three-term arithmetic progression an edge. Deleting a smallest set that meets all edges leaves a largest Sidon subset. Our [first proof](PROOF.md) establishes [Turcotte’s I11 conjecture](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md) by proving $11\tau\le3n+2m$ for sparse linear triple systems avoiding the specified five-edge configuration. Here $\tau$ counts the points in a smallest transversal, $n$ counts points and $m$ counts edges. The resulting $6/11$ improves [Rahim Iqbal’s reported 7/13](https://github.com/teorth/optimizationproblems/pull/706) by $1/143$.

The [degree-three estimate](FORTY-TWO.md) yields $23N/42$ if no point is in more than three progressions. The [transfer to unrestricted degree](TRANSFER.md) uses the eight-point exclusion of Open Problems Lab and gives $(131N+79c)/240$, where $c$ counts components containing edges. The [simultaneous covering argument](CENTRES.md) raises this to $(95N+57c)/174$ by reserving points on discarded edges before choosing several centres to omit at once.

**General transversal theorem.** The [second proof](GENERAL.md) establishes [Amin Ouahchi’s proposed inequality, Section 8](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex), $11\tau\le3n+2m+c$, for all finite linear triple systems avoiding the same configuration. This includes regular systems for which the sparsity assumption fails. The component term is sharp. In any connected equality case, there is a minimum transversal through any two prescribed points.

- [Main Sidon bound](CENTRES.md), [first transfer](TRANSFER.md) and [degree-three estimate](FORTY-TWO.md)
- [Sparse transversal theorem and Sidon application](PROOF.md)
- [General theorem](GENERAL.md) and [additional checks](check_general.py)
- [Sources and prior results](SOURCES.md)
- [Verification record](REVIEW.md) and [finite checks](check_thirty_three.py)
- [Research discussion and parallel approaches](https://github.com/1337isnot1337/solved-conjectures/issues/1345)

The proofs use finite case checks. They have had author checks only, with no independent review and no Lean formalization.

<details>
<summary>Citation</summary>

If you use this bound, please credit its authors and cite [Cinna Davis](https://itsdavis.com/) and the [Sidon bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/CENTRES.md), [general](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/GENERAL.md) or [sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/PROOF.md). Cite the [original sources](SOURCES.md) for their respective results. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
