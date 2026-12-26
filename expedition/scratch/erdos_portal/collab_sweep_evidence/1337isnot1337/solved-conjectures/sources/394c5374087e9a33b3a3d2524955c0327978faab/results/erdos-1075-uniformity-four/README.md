# Erdős’s jump conjecture for 4-graphs

**The four-uniform conjecture is false.** There are simple 4-uniform hypergraphs with normalized Lagrangians strictly above one and converging to one, in units where one edge has value one. Thus $`3/32`$ is the smallest non-jump for 4-graphs.

[Proof](PROOF.md) · [Sources and self-audit](REVIEW.md) · [Edge checks](four_check.py) · [Polynomial check](bernstein.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

## The statement

For any $`\gamma>1/256`$, there is a fixed $`\varepsilon>0`$ such that for every sufficiently large $`N`$ some 4-graph has at least $`(1+\varepsilon)(N/4)^4`$ edges, while each nonempty set of $`m`$ vertices spans fewer than $`\gamma m^4`$ edges.

[Erdős's 1974 conjecture](https://users.renyi.hu/~p_erdos/1974-10.pdf#page=6) predicts the opposite. [Gu](https://zenodo.org/records/22667633) disproved it in every uniformity from five onward, settling the universal question in [Erdős 1075](https://www.erdosproblems.com/1075). The proof here handles the separate case of four. With Gu's result, the only undecided uniformity in the endpoint question is three. The more general [classification problem](https://www.erdosproblems.com/837) remains open.

## How the example works

Start from two linked lists of vertices arranged on a cycle. A single extra edge can give a small gain on a closed cycle, but a direct adaptation of Gu's construction can also gain on a short path. The change here splits two weights between different factors of one cubic and removes an entire family of edges. In an ordered list, either all weights in the second list are small or the last sufficiently large one forces a loss on the first list.

The construction on $`2n+5`$ vertices gives explicit two-sided bounds.

```math
1+\frac{1}{64n^6}\le L(G_n)\le1+\frac{256}{3n},\qquad n\ge4.
```

For completeness, the lower side of the threshold is classical. Any positive density forces a complete 4-partite 4-graph with any prescribed fixed class size. Indeed, for a positive-density $`r`$-graph, a positive fraction of the $`(r-1)`$-sets have linearly many extensions. Counting fixed-size subsets of these extensions gives one common class whose link has positive density. Induct on $`r`$, starting with singletons. The balanced complete 4-partite examples have density at least $`3/32`$ and averaging gives a subset of any requested smaller size at least as dense. Thus every smaller threshold is a jump.

The proof is by hand. Two optional Python scripts check examples, arithmetic and a second derivation of the last inequality. There is no Lean verification, independent mathematical review or external refereeing.

If you use the construction, please cite [Cinna Davis](https://itsdavis.com/) and [the four-uniform proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1075-uniformity-four/PROOF.md), with credit to Gu for the earlier cyclic method. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
