# Sidon subsets of the cubes

**Partial theorem for [Erdős #1206](https://www.erdosproblems.com/1206).** There exists a single infinite set $`A`$ of positive integers for which the sums $`a^3+b^3`$ with $`a\le b`$ in $`A`$ are all distinct and, for every sufficiently large real $`x`$,

```math
|A\cap[x,2x)|\gg \frac{x^{8/9}}{(\log x)^{5/3}(\log\log x)^{2/3}}.
```

[Erdős (1980), p. 109](https://renyi.hu/~p_erdos/1980-03.pdf#page=21) asks for roots $`a_t\lt Ct`$. That is positive lower density. The theorem leaves open both this question and the finite linear lower bound. [Issue #1374](https://github.com/1337isnot1337/solved-conjectures/issues/1374) tracks the work.

## How the construction works

The identity $`1^3+12^3=9^3+10^3`$ illustrates the difficulty. A collision can involve one root far smaller than the other three. Choosing roots with probability proportional to a negative power of their size would then give extra weight to exactly these collisions.

1. The [two-small-root estimate](two-small-roots.md) counts collisions by the second-smallest root. It follows from three conic fibrations with unequal height cutoffs.
2. The [infinite construction](infinite.md) sends every cube through the same affine map modulo one. The allowed phase intervals move with scale, so that any collision still present has its two smallest roots within a factor of eight. Fourier estimates control how many collisions survive. Independent thinning followed by deleting only the largest root of each collision leaves many roots in every half of every sufficiently large dyadic block.

See the [source and proof audit](audit.md) for scope, references and verification. The proof is written mathematics with a finite arithmetic cross-check. The proof is not formalized in Lean and has not received independent review.

## Reproduction

From this directory run

```sh
python3 -I -O -B check.py
```

The [checker](check.py) enumerates the same set via sums and differences for second-smallest root at most 144. The largest root is then below 1728. Both enumerations found 225 collisions, including 110 primitive ones. Of the 225, 107 have largest root more than twice the second-smallest, and 45 have smallest root less than one eighth of the second-smallest. The script checks the three changes of variables, gcds, determinant minors, height and scale inequalities. These finite checks do not establish the analytic bounds.
