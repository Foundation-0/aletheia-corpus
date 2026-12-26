# Fractional general position conjecture for square grids

**Proved.** The exact fractional general position number of every square grid is given by the conjectured lower bound: corner truncation for even side length and checkerboard truncation for odd side length. The proof gives a minimum-weight fractional geodesic cover. The two orientations are coupled through the rank graph of the grid, using a linear potential whose boundary values satisfy a closed recurrence.

This resolves both assertions of [Conjecture 5.38 of Ullas Chandran, Klavžar and Tuite](https://arxiv.org/html/2501.19385v5#S5.SS4). The lower constructions and the two-flow formulation are from [Fitzpatrick, Janssen and Nowakowski (2006)](https://ajc.maths.uq.edu.au/?page=get_volumes&volume=34).

[Statement and proof](PROOF.md) · [Even orders](EVEN-EXACT.md) · [Odd orders](ODD-EXACT.md) · [Audit and literature search](AUDIT.md) · [Exact checker](verify.py) · [Tracking issue #909](https://github.com/1337isnot1337/solved-conjectures/issues/909)

**Verification:** Complete written proof and an exact rational regression independent of any optimizer. The shared Lean package does not cover this result. There is no external referee report.

## External Lean proof of the mission goal

[Exact values for even side lengths at least four and odd side lengths at least three](../../integrations/prove2me/missions/fractional-general-position-square-grids/goal.lean) · [Lean proof](../../integrations/mission-proofs/exact_fractional_value.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
