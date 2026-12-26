# Purity and the Erdős–Hajnal property

[ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture) · [Erdős problem 61](https://www.erdosproblems.com/61) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/332)

**Lean status:** partial. The [relaxed and ordinary lift theorems](FORMALIZATION.md) are formalized in Lean; the equivalence of purity with the polynomial bound is not. Written partial result. The general conjecture remains open.

The [Erdős–Hajnal conjecture](https://doi.org/10.1016/0166-218X(89)90045-0)
asks whether, for every fixed finite simple graph $H$, every nonempty graph
of order $n$ with no induced copy of $H$ has a clique or a stable set of
order at least $n^{c(H)}$ for some $c(H)>0$.

## What suffices for one forbidden graph

For each fixed $H$ the [polynomial bound is equivalent to purity](sparse-reduction.md)
in the sense of [Nguyen](https://arxiv.org/abs/2610.24887v2).
The following version with average densities is equivalent too.

There must be a constant $s\ge 2$ depending only on $H$. For each
$0<\epsilon\le 1/2$ and each $H$-free graph of order $n>\epsilon^{-s}$,
find at least $1/\epsilon$ disjoint blocks of size at least
$\epsilon^s n$ each. On each pair of blocks, the edge density must be at
most $\epsilon$ or at least $1-\epsilon$. Each pair makes its own choice.
There is no condition on the edges inside any block.

For instance, between three of the blocks two pairs could be dense and
the third sparse. A direct attempt to take their union need not give a
nearly empty or nearly complete graph. The proof controls this pattern
of choices by treating the blocks as vertices of a new graph.

## How the proofs fit together

1. The [relaxed lift theorem](free-lifts.md) starts with a suitable
   substitution power of $H$ with one vertex deleted. Each step replaces
   every vertex by two labels and adds an apex. Pairs of second labels
   are completely unrestricted. Every sufficiently long sequence forces
   an induced copy of $H$.
2. The [sparse reduction](sparse-reduction.md) uses this theorem to reach
   a class where a polynomial bound is known by substitution. It then
   works back through the classes, controlling the graph on the blocks
   at each step. A separate corollary treats a graph with a leaf.
3. The [ordinary lift theorem](iterated-lifts.md) starts from a single
   vertex under the original restriction on second labels. Its proof
   explains the stabilization technique. The relaxed proof stands on its own.

The argument gives no construction of the required blocks for an arbitrary
$H$. The [source and review notes](AUDIT.md) distinguish earlier equivalences,
results for paths, and the present reduction.
