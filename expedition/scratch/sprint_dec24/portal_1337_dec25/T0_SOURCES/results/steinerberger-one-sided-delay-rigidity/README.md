# Steinerberger’s one-sided delay rigidity conjecture

**Prior work.** The conjecture already fails by [Carlos Garzón and José Madrid, *On the frequency function of periodic quasianalytic and non-quasianalytic functions*, arXiv:2610.24953](https://arxiv.org/abs/2610.24953), posted 18 October 2026. Their Theorem 1.6(2) gives a smooth, periodic, mean-zero, non-sinusoidal function whose frequency function takes only the values 0 and q. Mean zero forces the value q at every negative point, and Steinerberger's own §3.1 derivation, rescaled by q, turns that function into a counterexample to this conjecture. They do not mention the delay statement. This page records a later and explicit counterexample, dated 27 November 2026, together with the exact classification of possible least periods. It is unranked and is not counted as a new resolution.

**Status:** Written disproof; independent internal review passed. **Formalization:** none in the shared package.

A mean-zero, sign-changing, smooth periodic function can satisfy the shifted differential identity at every negative point without being sinusoidal. Such examples exist for every least positive period T with 1/T nonintegral, and there is an exact elementary obstruction at the remaining periods.

[Proof](PROOF.md) · [Source and scope audit](AUDIT.md) · [Independent review](REVIEW.md) · [Coordination issue #1092](https://github.com/1337isnot1337/solved-conjectures/issues/1092)

This does not contradict the theorem for the globally imposed periodic delay equation. The separate conjecture about finitely many maximizing radii is not addressed here; Garzón and Madrid disproved it for smooth periodic functions in non-quasianalytic classes and proved it in quasianalytic ones.

## External Lean proof of the mission goal

[Smooth counterexamples at every nonresonant period](../../integrations/prove2me/missions/steinerberger-one-sided-delay-rigidity/goal.lean) · [Lean proof](../../integrations/mission-proofs/all_nonresonant_periods.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The obstruction at resonant periods is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
