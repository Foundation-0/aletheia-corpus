# Malek's conjecture

**Lean status:** partial. The scalar bounds in the slice argument and the strict comparison from the two estimates are checked. Their matrix hypotheses and the full equality classification are not in the shared package. [Lean source](../../lean/Conjectures/MalekSlice.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#malekslice)

For every nonnegative doubly stochastic matrix $`A`$ of order $`n\ge2`$ and every subpermanent degree $`0\le k\le n`$,

```math
\sigma_k(A)\ge
\sigma_k\!\left(\frac{nJ_n-A}{n-1}\right).
```

The proof covers all parameters and classifies equality. Its new step is a reciprocal-mean capacity estimate for the stable polynomial representing a proper subpermanent degree. The full-permanent endpoint is previously proved work.

This is the historical conjecture attributed to Malek in Cheon–Wanless's 2005 survey, equation (9), linked from [Minc's list](https://yair-lavi.com/mincs-list/). The live numbered C3 page cites Malek but does not separately state this all-degree extension. It is a named subsidiary in that source chain, not another resolution of numbered Conjecture 3. The source audit makes this eligibility limit explicit.

- [Complete proof and equality cases](proof.md)
- [Source and priority audit](source-audit.md)
- [Independent inequality review](review-inequalities.md)
- [Independent constants and text review](review-constants.md)
- [Exact scalar identity checker](verify.py)
- [Coordination issue](https://github.com/1337isnot1337/solved-conjectures/issues/145)

Both internal reviews found no mathematical gap. The exact checker uses only Python's standard library and tests scalar proof identities, not a finite set of matrices. Priority remains uncertain. A [Lean check](../../docs/verification/shared-lean-20261218.md#malekslice) covers scalar steps of the argument.

## External Lean proof of a mission statement

[Equality for every proper degree at least two](../../integrations/prove2me/missions/malek-subpermanent/proper-degree-equality.lean) · [Lean proof](../../integrations/mission-proofs/proper_degree_equality.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the equality case for 2 ≤ k < n. The inequality itself is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[All-degree inequality for the negative endpoint transform](../../integrations/prove2me/missions/malek-subpermanent/goal.lean) · [Lean proof](../../integrations/mission-proofs/negative_transform.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers the inequality displayed above for every $`n\ge2`$ and every $`0\le k\le n`$. The case $`k=n`$ is the earlier permanent theorem. Equality is not part of the statement. The separate proof above treats it for $`2\le k\lt n`$. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
