# Duke–Erdős–Rödl’s strong six-cycle problem

**Negative answer for every fixed $`0\lt\beta\lt1/2`$.** In 1984 Duke, Erdős and Rödl asked how many edges can always be kept in a graph so that any two retained edges lie together on a cycle of length at most six, with a four-cycle required when the edges meet. Each cycle must use only retained edges.

Without the four-cycle requirement the guaranteed order for $`n^{2-\beta}`$ edges is $`n^{2-3\beta}`$. We prove that for every such fixed $`\beta`$ there is an $`\eta(\beta)>0`$ such that, for all sufficiently large $`n`$, some bipartite graph with $`\lceil n^{2-\beta}\rceil`$ edges has no strong subgraph with more than

```math
O_\beta(n^{2-3\beta-\eta(\beta)})
```

edges. This answers the [1984 question in §3](https://users.renyi.hu/~p_erdos/1984-09.pdf) even for arbitrarily small fixed positive exponents. The optimal exponent for strong subgraphs remains open. The [source record](sources.md) separates this question from the eight-cycle problem and the unrestricted sparse reading of [Erdős 584](https://www.erdosproblems.com/584).

## How the construction works

A strong subgraph needs two common neighbors for every two active vertices on either side. We construct a graph whose vertices carry matrix indices and labels. A large compatible choice of left labels must agree with an affine map on many indices. For each possible affine map we arrange a direction in which a pair can have **at most one** common neighbor. A separate estimate controls the number of edges even when labels are chosen to maximize it.

[Read the proof](proof.md) · [Check the argument and reproduce the finite tests](audit.md) · [Research history](https://github.com/1337isnot1337/solved-conjectures/issues/1347)

**Verification.** Written proof and author self-audit. No independent review, journal refereeing or Lean verification is claimed. The [Python checks](check.py) test selected calculations. The proof uses no computational assumption.

## Credit and citation

Cinna Davis directed this research. OpenAI Codex developed the argument and checks. The construction builds on Eric Li’s shift lifts and uses the ordinary cycle-connectivity results of Richard Duke, Paul Erdős, Vojtěch Rödl, Guorong Gao and Run Zhao for comparison.

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-584-strong-c6/proof.md) and the [original problem](https://users.renyi.hu/~p_erdos/1984-09.pdf). When author background helps, link to [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
