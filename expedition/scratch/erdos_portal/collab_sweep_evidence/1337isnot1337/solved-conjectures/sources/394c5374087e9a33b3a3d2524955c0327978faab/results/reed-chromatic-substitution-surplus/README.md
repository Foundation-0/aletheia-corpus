# Reed’s ω, Δ, χ conjecture: substitution surplus

**Status:** Partial result on an open problem.

**Lean status:** none.

For a fixed bound on the number of modules, **all sufficiently large substitutions on connected quotients satisfy Reed’s bound whenever their individual modules do**. The modules can have unrelated sizes and chromatic numbers. The unrestricted conjecture remains open.

## Substitutions on a fixed number of vertices

A substitution replaces each vertex of a quotient graph by a nonempty graph. Between two replacements put all possible edges if their quotient vertices are adjacent, and none otherwise. The question is whether Reed's inequality

```math
\chi(G)\le\left\lceil\frac{\Delta(G)+1+\omega(G)}{2}\right\rceil
```

survives this operation. The [nonuniform substitution theorem](modules.md) answers yes for a connected quotient with at most $q$ vertices once the total order reaches an [explicit cutoff](cutoff.md). Thus a vertex-minimal counterexample with a bounded number of proper modules in such a partition would itself have bounded order. The cutoff is very large and depends on $q$.

The proof also gives a stability result. For fixed $q$, start with a large substitution of cliques on at most $q$ vertices. One may [edit a small fraction of all vertex pairs](exceptional.md) if the clique number drops by at most a sufficiently small fraction of the order. In particular the theorem allows an arbitrary exceptional set of sufficiently small relative size.

The central step is the [characterization of equality in the fractional bound](equality.md). For a connected graph equality holds exactly when the lower bound given by order divided by independence number attains the same value. Swaps between maximum stable sets give the [hitting-set and integer coloring lemmas](blockers.md) that recover the last few colors. The [audit](SUBSTITUTION-AUDIT.md) records sources, internal review and finite cross-checks. This is a written, unrefereed partial result.

## Earlier substitution results

Reed’s bound holds after uniform substitution over a connected noncomplete claw-free quotient, even with arbitrary inner graphs. A separate exact comparison treats local bounds under nonuniform substitution. The general conjecture remains open.

[Proof, sources and written audit](PROOF.md) · [Coordination issue #2308](https://github.com/1337isnot1337/solved-conjectures/issues/2308)

The [fractional recovery](FRACTIONAL-SURPLUS.md) absorbs rounding with module surplus; the [finite quotient certificates](FINITE-BLOWUP-CONES.md) test all clique weights via bounded cone generators; the [dual equality criterion](FRACTIONAL-EQUALITY.md) identifies when the fractional bound is strict. The [affine-ray theorem](AFFINE-RAY-PERIODICITY.md) describes eventual behavior on arbitrary mixed size rays, and the equality proof gives an explicit strict fractional gap under its common-neighborhood hypothesis.
