# Steinerberger’s closed-geodesic compactness problem

[Steinerberger (2019), Question 1.3](https://doi.org/10.1017/S0004972718001636) asks whether maximal absolute closed-geodesic averages are attained, with a length principle like that on the flat two-torus, in more general settings.

- [Hyperbolic surfaces](HYPERBOLIC.md): no. Every closed orientable hyperbolic surface admits a mean-zero smooth base function whose supremum is not attained, even when only simple closed geodesics are allowed.
- [Compact flat manifolds and compact connected Lie groups](ATTAINMENT.md): exact attainment for continuous functions, with a bi-invariant metric in the Lie-group case.
- [Compact symmetric and Besse products](PRODUCTS.md): the qualitative positive theorem extends to these products and their finite Riemannian quotients.
- [Approximation in negative curvature](NEGATIVE-APPROXIMATION.md): on any closed negatively curved manifold, a Hölder function has an ε-near-maximizing geodesic of length bounded linearly in the Hölder seminorm divided by ε.
- [Length on flat tori](LENGTH.md): exact optimizing length is not locally bounded in the smooth topology in dimensions at least three. For band-limited data the optimal length scale is sharp, as is an approximate length bound for Hölder data.
- [Prior-art audit](AUDIT.md): literature checks and limits of the claims.
- [Independent review](REVIEW.md)

This settles the hyperbolic extension in the negative for smooth functions and gives a positive qualitative group result, not a classification of all Riemannian manifolds. The real-analytic hyperbolic case is open. The independent internal review passed. The shared Lean package does not cover this result.

## External Lean proof of a mission statement

[Explicit higher-dimensional analytic family with exact growing optimal length](../../integrations/prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) · [Lean proof](../../integrations/mission-proofs/unstable_length.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The smoothness bound that makes this family an obstruction is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Attainment for every continuous periodic function](../../integrations/prove2me/missions/steinerberger-flat-torus-length/goal.lean) · [Lean proof](../../integrations/mission-proofs/exact_attainment.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is attainment on the standard flat tori of every dimension. The hyperbolic counterexample, the length bound and the other manifolds are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Positive unattained supremum, approximated by simple closed geodesics](../../integrations/prove2me/missions/steinerberger-hyperbolic-geodesic-nonattainment/goal.lean) · [Lean proof](../../integrations/mission-proofs/nonattaining_base_function.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers every torsion-free cocompact Fuchsian group: a smooth invariant mean-zero function whose absolute closed-geodesic averages have a positive supremum that no closed geodesic attains, with simple closed geodesics approaching it and a uniform gap at bounded length. The real-analytic case is not part of the statement and remains open. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
