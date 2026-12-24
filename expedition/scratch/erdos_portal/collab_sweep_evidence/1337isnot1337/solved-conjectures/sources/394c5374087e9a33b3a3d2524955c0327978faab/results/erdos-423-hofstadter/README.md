# Hofstadter’s consecutive-sum sequence

[Tracking issue 1456](https://github.com/1337isnot1337/solved-conjectures/issues/1456) · [Erdős 423](https://www.erdosproblems.com/423) · [OEIS A005243](https://oeis.org/A005243) · [Sources and prior work](sources.md)

Start with $`1,2`$. Take the least integer exceeding the previous term that is a sum of two or more consecutive earlier terms. The sequence starts

```math
1,2,3,5,6,8,10,11,14,16,17,18,19,21,22,24,25,29,30,32,\ldots .
```

**Open target.** Does $`a_n=n+o(n)`$? Equivalently, do the omitted integers have density zero? The number omitted up to $`a_n`$ is $`a_n-n`$. For the reverse direction, if $`a_n\le x<a_{n+1}`$ and $`a_n\sim n`$, then $`n/x\to1`$ by squeezing.

## Partial results

The [omission proof](omissions.md) gives $`a_n-n\gg \log n/\log\log n`$. It applies to any increasing sequence of positive integers in which every sufficiently large term is the sum of at least two consecutive earlier terms. Its key inputs are a family of test numbers with a unique ordinary representation and a count of representations crossing a prescribed block of missing integers. This answers [Quanyu Tang’s question](https://www.erdosproblems.com/forum/thread/423#post-3250) about a positive power of the logarithm.

The [growth proof](growth.md) gives, for each $`\epsilon>0`$,

```math
a_n\ll_\epsilon n^{(5+\sqrt{517})/20+\epsilon}.
```

A window of large prefix sums provides many translates of a much smaller initial segment. Their overlaps are controlled by the additive energy of the initial segment. This gives a local counting bound as well. A simpler version using only convex incidences gives exponent $`(1+\sqrt{10})/3+\epsilon`$.

[Proof audit](audit.md) · [Finite cross-checks](check.py)

**Lean status:** none. Written proofs with author checks. No independent mathematical review, refereeing or Lean verification of the new claims.

If you use these results, please credit Cinna Davis with Codex and cite [Cinna Davis’s site](https://itsdavis.com/) and [this package](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-423-hofstadter) or the specific proof you use. Please also cite the relevant original work in the [source list](sources.md). Cinna’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles give author context.
