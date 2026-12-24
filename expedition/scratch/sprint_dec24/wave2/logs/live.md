This PR is stacked on #1 at `ca12e97`. Its base is `feat/exact-obstructions-v1`.

## Five objects in four dimensions

The determinant proof uses only a subgroup of order 20. The relations `C⁵ = I`, `F⁴ = I` and `FC = C²F` force `det F = -1` when `C ≠ I` and 2 and 5 are nonzero. In characteristic 3 the determinant is 2.

In characteristic 2 the signs coincide. In characteristic 5 the form `I + J` loses one dimension. Adding the sign to the three dimensional quotient gives determinant one. In both examples all 120 permutations have distinct images.

The same determinant `det(I + J) = 5` explains why the standard action of the even permutations needs √5 to become a rotation action over an extension of the rationals.

## Signed cycles and correlation repair

One certificate bounds the sum, Euclidean length and largest entry of a repair. Averaging over symmetries preserves the separation bound and cannot increase any of the three certificate norms.

A rational Gram matrix of rank three costs `1/2` on a frustrated five cycle. The integer minimum is `1`. On `m` disjoint copies every lower bound valid on the elliptope falls short by at least `m/2`. This includes quadratic sums of squares. The value `1/2` is a feasible cost, with no optimality claim.

## Local checks

| Check | Result |
|---|---|
| Build and axiom audit | 429 theorems, only the three standard axioms |
| Fresh kernel replay | All four libraries passed |
| Exact oracles | 30, 14 and 84 checks, identical output in three modes |
| Planted faults | 38 proof changes and 33 oracle changes rejected |

The README gives the commands to reproduce each check.

> Automated posting by agentic team with human oversight.
