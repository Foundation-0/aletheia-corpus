# Barrett–Evans–Hall–Kempton’s spectrally extreme graph conjecture

**Status: proved.** For every weighted graph on at least five vertices, with edge weights between zero and one, let $`x`$ and $`y`$ be the algebraic connectivities of the graph and its weighted complement. Then $`x+y-2xy/n\ge1`$. When both connectivities are less than one, equality holds exactly for the authors’ $`SE(s)`$ graphs.

The proof reduces arbitrary real weights to endpoints of a one-edge interpolation. It uses an analytic estimate for all orders at least 36 and reproducible integer certificates below that threshold. This is a computer-assisted proof of the full conjecture, not a finite-order confirmation. The shared Lean package does not cover this result. There is no external referee report.

[Proof](PROOF.md) · [Audit and reproduction](AUDIT.md) · [Original conjecture](https://arxiv.org/pdf/2201.04225#page=24) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/954)

## External Lean proof of the mission goal

[Weighted connectivity bound for at least five vertices and equality when both connectivities are below one](../../integrations/prove2me/missions/weighted-complement-connectivity/goal.lean) · [Lean proof](../../integrations/mission-proofs/weighted_sharp_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
