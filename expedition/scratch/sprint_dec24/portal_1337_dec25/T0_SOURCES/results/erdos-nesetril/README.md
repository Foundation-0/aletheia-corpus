# Strong edge colorings from clique weights and center deletions

[ProofAtlas 494](https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture) · [Erdős 149](https://www.erdosproblems.com/149) · [Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339)

**Lean status:** none. Written partial results. The unrestricted conjecture remains open.

A strong edge coloring assigns different colors to edges that meet
or have adjacent endpoints. Each color class is an induced matching.
For a finite simple graph of maximum degree $d$, the parity-refined
[Erdős–Nešetřil conjecture](https://arxiv.org/pdf/2210.05915#page=20)
asks whether the following number of colors always suffices.

```math
 B(d)=d^2+\lfloor d/2\rfloor^2 .
```

## The degree-five case of the original bound

Every finite simple graph of maximum degree at most five has a strong
edge coloring with at most **31 colors**. For maximum degree five this
is the original upper bound $5d^2/4$ rounded down. The sharper target
is 29. There is no restriction on the number of vertices or edges.

The proof reserves one color to meet certain cliques in the square of
the line graph. It then measures how much the remaining edges can use
that color. Two exhaustive C++20 checks are part of the proof.

https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/degree-five-31.md

https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/AUDIT.md#degree-five

## A bound for components of limited size

For **even** $d$, the [component theorem](PROOF.md#the-resulting-bounds)
gives the conjectured number whenever each component has at most
$5d^2/2+2$ edges. This includes all components on at most $5d$ vertices.
It also gives that number, without a size bound, if removing one induced
matching per component leaves no triple of edges that is an induced
matching in the original graph.

For **odd** $d$, the parity-correct size result needs an additional
degree-sum condition. For example, when no two vertices of maximum
degree are adjacent the cutoff is $2B(d)+\lfloor3d/2+15/8\rfloor$
edges per component. The unrestricted odd-degree size estimate uses
a larger palette.

These statements use [Peng and Wu, Theorem 4](https://zenodo.org/records/25143307/files/main.pdf#page=5).
The [integral coloring argument](PROOF.md#an-integral-lemma-for-an-arbitrary-conflict-graph)
turns bounds on reciprocal sums over cliques into actual colorings
under size or independence conditions. The [audit](AUDIT.md) records
the precise preprint input and the limits of its verification here.

## Extending a coloring after deleting centers

The [extension theorems](PROOF.md#removing-centers-while-preserving-the-exact-parity-budget)
are independent of the preprint. Delete an independent set of vertices.
If every remaining vertex has at most $j$ deleted neighbors and the
remaining graph has a strong coloring with $B(d-j)$ colors, the coloring
extends with $B(d)$ colors for $j=1,2$ when $d\ge2$, and for $j=3$
when $d\ge4$ is even. In the one-step even case the deleted vertices
may also induce a matching and isolated vertices.

These arguments allow arbitrarily large graphs. They require a suitable
choice of centers and a coloring of the remainder within the smaller
budget. Existence of such choices in general is unresolved.
[Small graph checks](verify.py) illustrate the inequalities used in
both proofs.
