# Orientations of high-chromatic graphs

**Lean status:** none

**Partial results on [Erdős problem 761](https://www.erdosproblems.com/761).** Can we direct the edges of every graph of sufficiently high chromatic number so that any partition into a prescribed number of colours contains a monochromatic directed cycle? This is the ordinary Erdős–Neumann-Lara conjecture. It remains open, even for two colours.

Let $s=\chi(G)$ for a finite simple graph on $n$ vertices. Let $\delta(G)$ be the largest, over orientations of $G$, of the smallest number of acyclic classes covering the vertices. Passing from a cover to a partition by assigning each vertex to one of its classes preserves acyclicity.

## What is proved

* **A bound on every graph.** If $\delta(G)\le q$ for fixed $q\ge2$, then $s=O_q(\ln n/L_q(n))$, where $L_q$ means $q$ iterations of the natural logarithm. In particular, any sequence with $n\to\infty$ and $s\ge\epsilon\ln n$ for some fixed $\epsilon>0$ has $\delta(G)\to\infty$. The [proof](fixed-palette-order-bound.md) gives a quantitative estimate in this regime and a necessary lower bound on the number of disjoint cycles in a counterexample.
* **A bound independent of order for set-defined graphs.** In any fixed dimension $d$, take distinct tuples and test adjacency by any Boolean combination of equalities between coordinates of the two tuples. For $s\ge2$, some orientation requires at least $c_d s/(\ln(2s))^3$ colours even if we forbid only monochromatic directed four-cycles. The [proof](recursive/covers.md) works via fractional local biclique covers. It also treats covers by bipartite graphs of bounded induced matching number. The [integral cover argument](biclique-covers.md) gives the two finite lemmas used there.
* **A limitation on possible proofs.** At any chromatic number $s\ge 2$, for any fixed number of orientations and any prescribed girth, there are graphs of degeneracy exactly $s-1$ on which the orientations always have a common induced acyclic set of chromatic number $s$. The [construction](recursive/README.md) shows why controlling the chromatic number of individual acyclic sets can fail even at minimum degeneracy. It does not give a bounded cover.

[Source comparison and proof checks](audit.md) · [Earlier bounds and examples](../../docs/erdos-neumann-lara-research.md) · [Open problem and research record](https://github.com/1337isnot1337/solved-conjectures/issues/69)

## Reproduction

From the repository root run the two Python diagnostics with assertions enabled.

```bash
python3 results/erdos-761-orientations/checks/check-forbidden-colour-record.py
python3 results/erdos-761-orientations/recursive/check_covers.py
```

The [record check](checks/check-forbidden-colour-record.py) enumerates all graphs, three-colour assignments and sample sets on four vertices. The [cover and insertion check](recursive/check_covers.py) tests finite instances of the other arguments. The theorems rest on the written proofs. No independent review or formal verification is claimed.
