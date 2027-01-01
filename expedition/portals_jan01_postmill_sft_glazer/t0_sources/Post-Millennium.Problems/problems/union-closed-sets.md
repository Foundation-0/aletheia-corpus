# Union-Closed Sets Conjecture (Frankl's Conjecture)

## Statement

For every finite union-closed family $\mathcal{F}$ of finite sets (not consisting solely of $\emptyset$), there exists an element $x$ belonging to at least half of the sets in $\mathcal{F}$:
$$|\{A \in \mathcal{F} : x \in A\}| \ge \frac{1}{2}|\mathcal{F}|.$$

## Why It Matters

A central open problem in extremal combinatorics; Gilmer's entropy argument (2022) and subsequent improvements establish a constant bound just under $0.382$.

## Current State

**Statement formalised** (`IsUnionClosed`, `FranklConjecture`, `frankl_of_singleton_mem`, and `frankl_of_pair_mem` proved `sorry`-free, along with elementary small-cardinality and empty-universe cases).

## What Would Have to Be True to Finish

A formalisation of the statement and entropy/combinatorial lower bounds, plus a refereed, human-readable proof for constant $1/2$.

## Lean File

[`PostMillenniumProblems/Combinatorics/UnionClosedSets.lean`](../PostMillenniumProblems/Combinatorics/UnionClosedSets.lean)
