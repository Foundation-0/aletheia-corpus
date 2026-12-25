# Koiran’s real τ-conjecture for two products of binomials

**Unrestricted gaps.** Two products of $k$ binomials each can have a difference with at least $(2/\pi^2-o(1))k\log k$ distinct positive roots. Every factor is $1+x^d$. Even the ratio between the largest and smallest exponents can be arbitrarily close to one. The products have equal degree and coefficients in $`\{0,1\}`$. This rules out a linear root bound in expression size for this class.

[Superlinear construction](LOWER.md) · [Exact example checks](check.py)

**Comparable gaps.** For $p$ powered binomial bases of the form $1\pm x^d$ and any fixed bound on the ratio of the largest to smallest $d$, the [upper bound](COMPARABLE.md) is quadratic in $p$. No minimum spacing is needed. Thus for each fixed ratio cap strictly greater than one, the maximum lies between order $p\log p$ and order $p^2$.

**Divisibility chains.** The exact maximum is $2p$ distinct positive roots for the following class. Take the nonzero difference of two products with $p\ge1$ powered binomial bases in total. Allow real nonzero constant and monomial factors on either side. After removing monomials and constants, each base must be $x^d+a$ with $a>0$, and each distinct exponent gap $d$ must divide the next in increasing order. Count a powered base once, regardless of its positive integer multiplicity.

[Upper bound and matching examples](PROOF.md) · [Source comparison and audit](AUDIT.md) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/2458)

The divisibility-chain proof tracks sign changes of a measure as the exponent scale increases. A logarithmic derivative turns multiplication into addition, so a new binomial introduces a single atom. The same argument covers some nonintegral ratios between consecutive gaps and allows an additional polynomial in the largest power on each side.

When the gaps belong to a dyadic ladder $d,2d,4d,\ldots,2^L d$, either sign is allowed in every binomial. The real-root bound in this case depends on $L$ as well as the number of bases.

[Koiran’s Conjecture 3](https://arxiv.org/pdf/1004.4960v4#page=17) asks for a universal polynomial bound for arbitrary sums of products of sparse polynomials. This remains open.

**Lean status:** partial. The unrestricted-gap lower bound is [formalized in Lean](FORMALIZATION.md); the upper bounds are not. Written proof with author checks and an [internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2479#issuecomment-7718491445) by a second Codex worker. No external refereeing.
