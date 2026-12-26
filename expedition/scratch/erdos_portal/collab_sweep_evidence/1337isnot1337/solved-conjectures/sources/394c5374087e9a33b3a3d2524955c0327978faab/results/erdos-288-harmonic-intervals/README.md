# A growing range of totals in Erdős and Graham's harmonic interval problem

**Partial result, 12 December 2026.** Consider two finite nonempty intervals of positive integers. Count terms in the intersection twice. [Erdős and Graham, printed p. 34](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30) asked whether the sum of the reciprocals from both intervals is an integer for only finitely many pairs.

Write the disjoint intervals in increasing order as $`[a,b],[c,d]`$. Fix $`6/7\lt\theta\lt1`$. There are only finitely many disjoint pairs with positive integer total $m$ satisfying

```math
m\le (\log b)\exp\big(-(\log\log b)^\theta\big),\qquad b\ge3.
```

For example take $`\theta=7/8`$. The bound eventually exceeds $`M(\log b)^\kappa`$ for every fixed $`\kappa\lt1`$ and $`M\gt0`$. This includes each fixed total and allows both lengths to vary. The full problem remains open. Totals comparable with $`\log b`$ are outside this range.

[Separation theorem and proof](proof.md) · [Sources and audit](audit.md) · [Exact examples](check.py) · [Erdős 288](https://www.erdosproblems.com/288) · [Issue 1132](https://github.com/1337isnot1337/solved-conjectures/issues/1132)

## How the two bounds fit together

The [proof](proof.md) keeps the endpoint corrections to the logarithmic approximation of a harmonic sum. It expands many monomials in the two endpoints at once. Copies with different exponential factors let us impose many vanishing derivatives while controlling the size of the integer coefficients. A separate determinant argument prevents a small polynomial relation between the endpoints from invalidating the conclusion.

Here is the application, including the prime-factor input. For overlapping intervals the union is a single interval $`[r,s]`$, with each term counted once or twice. As in [Nayak, Lemma 3.1 and Theorem 3.2](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view), suppose $`s\ge3`$ and the length $k$ is at least two. If $`r\le k`$, Bertrand's postulate supplies an odd prime in the upper half of $`[1,s]`$ belonging to the union, using three for $s=3,4$. If $`r\gt k`$, Sylvester's theorem supplies a prime above $k$ dividing the product. Either way an odd prime divides just one denominator and cannot cancel. A singleton union has total $2/r$. Thus only the four unordered pairs supported on $`\{1,2\}`$ with integral sum occur in the overlapping case.

For disjoint intervals set $`k=d-c+1`$. By [Nayak, Theorems 4.1 and 4.2](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view) we have $`k\lt b`$ and each upper term's denominator divides the least common multiple of $1$ through $b$. Indeed if $`c\le k`$, a prime in the upper half through $d$ occurs just once and exceeds $b$. If $`c\gt k\ge b`$, apply Sylvester to the upper block. Finally, a prime power above $b$ in any upper denominator would occur in just one denominator because $`k\lt b`$, preventing cancellation at that prime. Thus bounded $b$ allows only finitely many pairs.

For clarity we give the part of the [scale separation argument](https://github.com/1337isnot1337/solved-conjectures/blob/71c8e3516a0680c4cdb1ab1f55c8a676fa8a2f38/research/erdos-288-harmonic-intervals/scale-separation.md) we need. Suppose $`b\to\infty`$ along disjoint solutions and put $`B=\log b`$. The upper interval contains no prime, so $`d/c\to1`$ by the prime number theorem. Its reciprocal sum tends to zero. Integral comparison gives $`a\le(e^{-1}+o(1))b`$. Every prime $`b/2\lt p\le b`$ appears by itself in the lower interval and must divide some upper denominator. Hence $`k\log d\ge (1/2+o(1))b`$.

We claim $`\log d\gt B^{4/3}`$ eventually. Otherwise on a subsequence $`k\gg b/B^{4/3}`$ and $`\log k\sim B`$. If $`c\lt k^{1.9}`$, the prime-gap estimate of Baker, Harman and Pintz gives a prime in this block for large $k$, since $`d=O(k^{1.9})`$ and $`1.9\cdot0.525\lt1`$. Otherwise use Sander's large-prime-factor bound for $k$ consecutive integers beginning at $c$. See [Shorey and Tijdeman, introduction and Section 1.1](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf#page=3) for these estimates and Sylvester's theorem. For fixed $`\lambda=1/2`$ the required range

```math
k^{1+\lambda}\le c\le
\exp\left(s\frac{(\log k)^{3/2}}{\sqrt{\log\log k}}\right)
```

holds for any fixed positive $s$ eventually, since $`\log c\le B^{4/3}`$. The largest prime factor is at least a positive constant times

```math
k\exp\left(t\frac{(\log k)^3}{(\log c)^2}\right)
\ge k\exp\left(t'B^{1/3}\right)
```

for some positive $t,t'$. This exceeds $b$, again impossible.

Choose $`1-\theta\lt\sigma\lt 1/7`$ and $`D=\lfloor(\log B)^\sigma\rfloor`$. Since $`2DB=o(B^{4/3})`$, every sufficiently large disjoint solution satisfies

```math
0\lt m-(H_b-H_{a-1})=\sum_{j=c}^d\frac1j
\le\frac{k}{c}\lt b^{-2D}.
```

This contradicts the [separation theorem](proof.md) throughout the stated range.

## Credit and verification

OpenAI Codex and [Cinna Davis](https://itsdavis.com/) developed this extension in the [research package](https://github.com/1337isnot1337/solved-conjectures/tree/fdb93b7719ad1d9c60acb8c629b1c61a730734c7/research/erdos-288-harmonic-intervals/growing-totals). The [audit](audit.md) credits the earlier scale and fixed-total arguments and records the scope of the finite checks. There has been no independent mathematical review and no Lean formalization.

<details>
<summary>How to cite</summary>

If you use this result, please credit the authors and cite [itsdavis.com](https://itsdavis.com/) and the [specific proof](https://itsdavis.com/solved-conjectures/results/erdos-288-harmonic-intervals/proof/). Please also credit any cited earlier work that you use. For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).

</details>
