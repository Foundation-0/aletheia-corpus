# Erdős–Harzheim distinct consecutive sums

**Partial results on [Erdős 357](https://www.erdosproblems.com/357).** Let $`f(N)`$ be the greatest length of a strictly increasing list of positive integers at most $`N`$ whose nonempty consecutive sums are all different. Equivalently, the partial sums, including zero, are Sidon marks with strictly increasing gaps. [Erdős and Harzheim](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) asked how fast $`f(N)`$ grows. Whether $`f(N)=o(N)`$ remains open.

## Finite lists

For some absolute $`c>0`$ and all sufficiently large $`N`$,

```math
f(N)\ge c\sqrt{N\log N}.
```

Thus $`f(N)/\sqrt N`$ tends to infinity, answering the boundedness question in [Chandler Snively's manuscript, Section 8](https://github.com/dreadpiratechan/erdos-357/blob/58025bf3b27889103eb32ce4f39c8bf6610a5c76/manuscript/main.tex#L881-L886). A random perturbation of convex marks controls near equalities through each mark and each pair. A matching theorem of Delcourt and Postle then selects one integer from each list without creating a collision.

The construction can append this many new terms to any fixed valid prefix once $`N`$ is sufficiently large for that prefix. Repeating gives a single infinite list with $`a_n=O(n^2/\log n)`$ at infinitely many indices.

[Proof](lower.md) · [Prior work and proof audit](lower-review.md) · [Finite check](check_lower.py)

## How local information can help

The [prime-length argument](prime-windows.md) bounds the total length of disjoint runs on which the marks are within bounded error of quadratics with a common real second derivative. It also proves that a run of marks within bounded error of one polynomial of bounded degree has length $`o(N)`$, uniformly in the coefficients.

There is a limit to what short sums alone can prove. [Rounded exponential marks](short-lengths.md) give a sequence of length at least $`(1/(8\sqrt e)-o(1))N`$ with all sums distinct through length $`c\sqrt{\log N/\log\log N}`$ for all sufficiently large $N$, and through length $`c\log N`$ for infinitely many $N$. This condition allows collisions between longer blocks.

[Proof audit](local-review.md) · [Prime-length checks](check_prime_windows.py) · [Exact short-sum examples](check_short.py)

## Infinite lists and the greedy rule

[Erdős, 1977, pp. 70–71](https://static.renyi.hu/~p_erdos/1977-27.pdf#page=28), also asks about infinite sequences. The choice rule has a material effect on what we prove.

- **Uniform subquadratic growth.** Any fixed valid prefix extends to [one infinite sequence](all-scales.md) with $`a_n=O(n^2\log\log n/\log n)`$ at every sufficiently large index. This uses [bounds for near equalities](windows.md) and separate congruences for interactions between different scales. See the [proof audit](block-review.md) and [finite checks](check_blocks.py).
- **Prescribed asymptotic shape.** A [construction with cubic marks](quadratic.md) extends any fixed valid prefix with $`a_n=Cn^2+O(n^{3/2})`$ for one absolute $`C>0`$, giving uniform quadratic growth. A [separate 2-adic argument](infinite.md) also allows prescribed target marks up to a rounding error.
- **Least admissible terms, starting with 1.** The [greedy proof](greedy.md) gives $`\sum_{n\le X} a_n/n^4=O(\log\log X)`$. For every $`\eta>0`$ the indices with $`a_n\ge\eta n^3`$ have logarithmic density zero. Whether the greedy sequence is pointwise subcubic remains open.

[Source, audit and reproducible checks](sequence-review.md) · [Cubic marks](check_quadratic.py) · [2-adic rounding](check.py) · [Greedy witnesses](check_greedy.py)

## Verification and credit

**Lean status:** none. Written arguments with finite Python cross-checks. No independent mathematical review or refereeing. The scripts do not prove the asymptotic statements. See [issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349) for the research history.

If you use these results, please credit these notes by Cinna Davis with Codex, cite [Cinna Davis's project site](https://itsdavis.com/) and link to [this package](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-357-distinct-consecutive-sums) or the specific proof you use. Please also cite the original problems and results used. Cinna's [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles give additional author context.
