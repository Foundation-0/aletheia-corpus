# Charlton et al.’s distinct D’Arcais zeros question

**Answered yes.** The D’Arcais polynomials have infinitely many distinct zeros in the open right half-plane. More strongly, a positive proportion of indices has such a zero at a distance of order the reciprocal of the index.

The proof passes to a scaled entire limit. A strict Hurwitz minor forces a zero in the open right half-plane, and local uniform convergence transfers it back to the polynomials.

- [Complete proof](PROOF.md)
- [Independent audit and prior-work scope](AUDIT.md)
- [Discovery issue #419](https://github.com/1337isnot1337/solved-conjectures/issues/419)

## External Lean proof of the mission goal

[Infinitely many distinct zeros in the open right half-plane](../../integrations/prove2me/missions/darcais-distinct-right-half-plane-zeros/goal.lean) · [Lean proof](../../integrations/mission-proofs/infinitely_many_distinct_zeros.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The mission asks for infinitude. The positive-proportion conclusion is separate. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of a mission statement

[Quantitative location on a set of indices of positive lower density](../../integrations/prove2me/missions/darcais-distinct-right-half-plane-zeros/positive-density-scale.lean) · [Lean proof](../../integrations/mission-proofs/positive_density_scale.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the positive-proportion conclusion. The scaled limit along multiples of primes is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
