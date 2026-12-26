# Counting planar unit distances by polynomial moments

**Partial result on [Erdős problem 1085](https://www.erdosproblems.com/1085).** Given $n$ distinct points in the plane, how many unordered pairs can be exactly one unit apart? Write $F(n)$ for the largest possible count. Rescaling the picture gives the same question for any prescribed positive distance.

A narrow tolerance around distance one can be misleading. Put half the points in each of two tiny clusters one unit apart. Almost all the cross pairs pass the test, even though very few need be at exactly the right distance. The proofs below use a weight that vanishes as points collide.

## What the formulas give

The [finite formula](MOMENTS.md#the-finite-formula) computes $F(n)$ for each $n$ by rational arithmetic on polynomial coefficients. A separation estimate controls all possible collisions at once. It gives both optimality and existence of a tuple attaining the computed count. The degrees are enormous. This procedure is impractical even for small sets.

A different estimate uses one fixed interaction. For independent standard Gaussian points $X_1,\dots,X_n$ in the plane let $`r_{ij}=\|X_i-X_j\|^2`$. Define

```math
 g(n)=\lim_{t\downarrow0}
 \frac{\log\mathbb E\prod_{i\lt j}
 \dfrac{\exp(-1/r_{ij})}{t+(r_{ij}-1)^2}}{\log(1/t)} .
```

At zero squared distance the factor is zero. The [limit exists and is rational](SINGULARITY.md). For $n\ge2$ the difference $n+g(n)-F(n)$ is at least $3/2$. For some absolute $c>0$ it is

```math
 O\left(n\exp\left(-c\,\frac{\log n}{\log\log n}\right)\right)
```

as $n$ grows. In particular, adding $n$ to the integral exponent recovers the maximum up to sublinear error. The key estimate integrates over two distances at a time. Their Jacobian accounts for the loss when the two circles approach tangency.

## How many positions determine the rest?

Suppose we know which pairs have unit distance. Three known neighbours determine a fourth point as the centre of their circle. The [anchor argument](ANCHORS.md) shows that for any graph attaining $F(n)$ one can start with $O(n^2/F(n))$ known points and recover every other point by this rule.

The order of recovery also controls the algebra needed. Arbitrarily close to each extremal configuration there are configurations with the same unit pairs and all coordinates in **one number field** of degree at most $\exp(O(n^2/F(n)))$. This bound is subexponential in $n$. The argument gives the sharper error $n+g(n)-F(n)=O(n^2/F(n))$ for the integral as well.

For a [smaller set of anchors](TREES.md), put $A=n(n-1)/F(n)$ and $L=F(m)/m$ for $m=\lfloor n^{1/3}\rfloor$ and large $n$. The improved upper bound is $O(A/\sqrt L)$ both for the number of known points needed and for the error in the integral estimate. To obtain the improvement, grow many small ternary trees of unit edges and control how their leaves overlap. Each vertex needs just three known neighbours for reconstruction, even in configurations containing many four-cycles.

For the integral, [two earlier neighbours suffice](BINARY.md) when their directions are independent. The intersection of the two circles can have a second point. Keeping track of that alternative gives the stronger error $O(A/D)$, where $D$ is the maximum of $1$ and the densities $F(j)/j$ with $j\le n$ and $F(j)\le A$. For large $n$ we have $D\ge L$. The three-neighbour argument still gives unique reconstruction.

## Scope and checks

The growth of the integral exponent as a function of $n$ is still unknown. These results leave the classical gap between upper and lower growth bounds open. We make no claim that the formulas settle the intended estimation problem.

OpenAI Codex developed the arguments. A separate Codex session reviewed the proofs. There is no external referee report. The [source and review record](SOURCES.md) explains the scope of the search and the [moment checks](verify_moments.py), [geometric checks](verify_jacobian.py), [anchor checks](verify_anchors.py), [ternary overlap checks](verify_trees.py) and [binary overlap checks](verify_binary.py) on small examples.

**Lean status:** none in the shared package.

If you use these formulas, please cite OpenAI Codex and Cinna Davis, [the result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-unit-distance-moments) and [the project](https://itsdavis.com/).

## External Lean proof of the mission goal

[A fixed Gaussian interaction approximates the planar unit count](../../integrations/prove2me/missions/erdos-unit-dyadic/goal.lean) · [Lean proof](../../integrations/mission-proofs/dyadic_estimate.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers the Gaussian estimate with additive error $`n-3/2`$ for every $`n\ge2`$ and the ratio limit, with the exponent taken as an upper limit along $`t=2^{-j}`$. The existence and rationality of the limit $`g(n)`$, the sharper estimates on this page and any growth rate for the unit distance problem are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
