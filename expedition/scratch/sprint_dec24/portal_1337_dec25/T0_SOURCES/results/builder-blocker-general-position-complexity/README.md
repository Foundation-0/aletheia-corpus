# Builder–Blocker general position complexity conjecture

**Proved.** The decision problems for both starting orders in the Builder–Blocker general position game are PSPACE-complete, even on graphs of diameter two.

This resolves both parts of [Klavžar, Tian and Tuite, Conjecture 11](https://doi.org/10.22049/cco.2024.29122.1854). In the Builder-start game, a large universal clique forces the maximizing player's opening; in the Blocker-start game, a large set of leaves forces the minimizing player's opening. Once the universal vertex is played, the remaining choices simulate the optimization version of Node Kayles.

[Proof](PROOF.md) · [Audit and priority search](AUDIT.md) · [Exact minimax checker](verify.py) · [Tracking issue #916](https://github.com/1337isnot1337/solved-conjectures/issues/916)

**Verification:** Complete written proof and an exact minimax regression. The shared Lean package does not cover this result. There is no external referee report.

## External Lean proof of the mission goal

[PSPACE-completeness when Builder starts and when Blocker starts](../../integrations/prove2me/missions/builder-blocker-general-position-complexity/goal.lean) · [Lean proof](../../integrations/mission-proofs/both_starters.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This covers PSPACE-completeness in the standard sense, for Turing machines with polynomial space and polynomial-time many-one reductions from every PSPACE language, for both starting players. The inputs are graphs of diameter two with the threshold in unary, so hardness holds even for these graphs. Membership for graphs of larger diameter and the exact game values in the written proof are not part of the statement. The Lean proof uses the same two host graphs, but it proves the hardness of the game played inside them instead of citing it. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
