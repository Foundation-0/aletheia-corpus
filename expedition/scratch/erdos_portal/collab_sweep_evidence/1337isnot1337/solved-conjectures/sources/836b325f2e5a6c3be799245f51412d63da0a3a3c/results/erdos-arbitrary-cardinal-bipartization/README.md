# Erdős’s arbitrary-cardinal bipartization conjecture

The written proof passed independent mathematical review within the repository.

**Lean status:** full. The finite bipartization bound holds for the stated arbitrary infinite cardinal and every positive tolerance. The additional question about exact size ℵ₁ is separate. Sharpness for a fixed shift order is also outside this check. [Lean source](../../lean/Conjectures/CardinalBipartization.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#cardinalbipartization)

For every positive real exponent increment and every infinite
cardinal, there is a graph whose chromatic number exceeds that
cardinal, but whose every nonempty finite subgraph can be made bipartite
by deleting fewer than its order to the power one plus the
specified increment. This is Erdős's arbitrary-cardinal
construction, not the separate exact-ℵ₁ question.

**External Lean proof.** [@Louis’s Lean proof](https://prove2.me/submissions/a0a11583-d923-4c5f-ae13-92ac24602fd8) formalizes the full arbitrary-cardinal statement, including the finite edge bound. The separate exact-ℵ₁ question remains outside its scope. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

- [Proof](PROOF.md)
- [Primary statement and priority audit](SOURCES.md)
- [Why the exponent is sharp for any fixed shift order](SHIFT-EXPONENT-SHARP.md)
- [Independent review](REVIEW.md)
- [Orientation replay](check_shift_orientation.py) and [window and odd-girth replay](check_shift_bridges.py)

The written proof has no external referee report. The finite replays check
parts of the construction; the proof handles all graphs in the
chosen shift family and the transfinite chromatic lower bound.
