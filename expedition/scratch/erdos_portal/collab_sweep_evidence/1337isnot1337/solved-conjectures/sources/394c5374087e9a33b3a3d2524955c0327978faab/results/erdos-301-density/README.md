# A sharp density formula for unit-fraction-free sets

How large a set of denominators can we take up to $N$ if no member's reciprocal is the sum of the reciprocals of two or more other distinct members?

Write $f(N)$ for the largest size. Each positive integer $M$ gives a finite upper bound by grouping denominators into disjoint scaled copies of the divisors of $M$. Write $C$ for the infimum of the resulting asymptotic coefficients.

**The infimum is exactly the upper limit, and the ratio is close to it for most sizes.** We prove

```math
 \limsup_{N\to\infty} f(N)/N=C,\qquad
 \sum_{\substack{N\ge2\\ |f(N)/N-C|\ge\varepsilon}}\frac1{N\log N}
 \lt\infty
 \quad\text{for every }\varepsilon\gt0 .
```

Thus no asymptotic linear upper bound can improve on the infimum. This answers part of [Della Pietra's question](https://github.com/donalddellapietra/erdos-301-proof/blob/789c6f045dbc81da3811031247d186a7128dafce/README.md#what-this-settles-and-what-it-does-not).

The proof works for any condition preserved under taking subsets and dividing by a common factor. Restricting the prime factors to a fixed list gives an upper bound. As the list grows, the cost of each new prime is nonnegative. The sum of these costs bounds how often the actual maximum can fall below the predicted density.

[Proof](proof.md) · [Prior work and verification](prior-art.md) · [Finite checks](check_density.py)

## Which long relations can prevent ordinary convergence?

For each prime power, split the denominators in a relation into the ones it divides and the ones it misses. Two splits cross when all four intersections are nonempty. If we only forbid relations whose splits from primes above a fixed cutoff are pairwise compatible, the optimal ratio **converges at every length, even when the length is unrestricted**.

The proof arranges compatible splits on a tree. Each internal vertex carries a three-term addition. Counting the common divisors between adjacent vertices gives a uniform removal theorem. Any failure of the original limit would require linearly many disjoint relations with crossing splits from arbitrarily large primes.

[Tree argument and density theorem](tree-removal.md) · [Scope and verification](tree-audit.md) · [Exact finite checks](check_trees.py)

## How large can the upper limit be?

A [three-summand argument](ordinary/proof.md) gives $`C\le179/240`$, about $0.745833$. Forbidding only sums of three distinct reciprocals already gives an upper coefficient of $3/4$. The improvement uses just the dilates of $`1/6=1/10+1/15`$.

The proof constructs distinct-denominator identities for which the individual denominators sample short intervals with controlled concentration. In particular, for every fixed prime cutoff there are linearly many disjoint identities with large primes marking all six possible pairs. This rules out uniform deletion for unrestricted crossings. It does not show that these identities occur in an optimal set for the restricted problem.

[Second moment](ordinary/second-moment.md) · [Sources and checks](ordinary/README.md) · [Finite checks](ordinary/check_marginals.py)

## Which crossing splits permit removal?

The [common-position theorem](crossing/) allows crossing marks of prime powers at every length. It applies when all large-prime marks containing at least two positions and omitting at least two share a position. That position can depend on the identity.

For a reciprocal equal to a sum of three others, draw an edge whenever a prime power with prime above a fixed cutoff divides exactly the two indicated denominators. The [four-position theorem](four/) gives a sharp threshold. With at most three distinct edges, deleting an arbitrarily small proportion of the integers meets all such identities having a split above a sufficiently large second cutoff. For every fixed graph with at least four edges, disjoint identities of exactly that graph, with every split above the second cutoff, can cover all but $o(N)$ integers. The ordinary density exists for the union of the compatible, common-position and at-most-three-edge restrictions.

The [transfer theorem](transfer/) gives ordinary limits for prime-fiber and fractional variants. Its [sampling argument](transfer/sampling.md) also underlies the packing proof. Passing from distributions on admissible sets to one simultaneous integral choice across all fibers is still open.

[Removal](four/removal.md) · [Packing](four/packing.md) · [Second moments for sparse graphs](four/moments.md) · [Matching](four/matching.md)

## Scope

These are partial theorems on the estimate requested by [Erdős and Graham, p. 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33), listed as [Erdős problem 301](https://www.erdosproblems.com/301). The exact numerical value and convergence at every sufficiently large scale remain open here. Previous work includes a claim beating one half and several numerical upper bounds. The proofs here are independent of those estimates.

**Lean status:** None. Written proof with self-checks. No independent review or external refereeing is claimed.
