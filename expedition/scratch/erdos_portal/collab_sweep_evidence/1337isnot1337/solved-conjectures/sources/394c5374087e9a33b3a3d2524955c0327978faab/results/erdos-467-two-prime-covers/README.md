# Erdős–Graham’s two-colour prime covering problem

Pick one residue class for each prime up to $x$ and colour each prime red or blue. How long an interval can receive both a red and a blue hit at every point?

Write $H(x)$ for the largest possible length and $U(t)=\log\log t/\log\log\log t$. The [smooth split](smooth-split.md) gives

```math
 H(x)\gg x/U(x).
```

It leaves the smallest primes to one colour and lets the other cover multiples of the intermediate primes. The largest primes repair the remaining misses individually.

## When the loss is necessary

For an interval $[1,X]$, impose one condition only on primes in the band

```math
 X^\delta\lt p\le X/\exp(\exp(cU(X))).
```

Within each colour, require all classes there to come from the same integer centre in the interval. The two centres may differ. The colours, centres and all classes outside the band can change with $X$.

For some fixed positive $`\delta,c`$ the [middle-prime obstruction](middle-interval.md) gives the sharp order

```math
 \min\{\text{prime cutoff needed for both covers}\}\asymp X U(X).
```

Even using every prime up to $X$ leaves at least a constant times $`X U(X)/\log X`$ missed colour hits. The proof also treats roots of two primitive affine forms with bounded positive leading coefficients and roots near the interval. It counts products of primes of one colour that avoid the other colour's arbitrary small classes, then bounds the capacity of the largest primes to repair them.

## A different restriction, with arbitrary residues

Suppose each colour asymptotically receives half the reciprocal prime mass on every fixed power interval, with the small-prime bound in [the tradeoff theorem](balanced-partitions.md). These conditions hold, for instance, for a fixed partition of relative prime densities one half.

Let $A(k)$ be the least diameter of a set of $k$ integers missing a residue class modulo every prime. If such balanced partitions can cover intervals of length $X$ in both colours using primes up to $X$ for arbitrarily large $X$, then

```math
 \liminf_{k\to\infty}\frac{A(k)}{k\log k}\le\frac{\pi}{4}.
```

This would contradict the prediction in [Erdős 1204](https://www.erdosproblems.com/1204). The implication is unconditional. Its premise remains open.

## What remains open

[Erdős and Graham, printed p. 93](https://fanchung.ucsd.edu/ron/papers/80_11_number_theory.pdf#page=89) ask for both covers up to the cutoff, with **no restriction** on the middle classes. See [Erdős problem 467](https://www.erdosproblems.com/467) for the precise quantifiers. The bounds above are partial results.

[Sources and proof checks](audit.md) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1119)

These are written proofs with author checks. There is no Lean formalization or independent mathematical review.

<details>
<summary>How to cite these bounds</summary>

If you use the results, please credit the authors, cite [Cinna Davis](https://itsdavis.com/) and link to the [construction](smooth-split.md), [obstruction](middle-interval.md) or [tradeoff](balanced-partitions.md) you used. Please cite Erdős and Graham for the question. When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).

</details>
