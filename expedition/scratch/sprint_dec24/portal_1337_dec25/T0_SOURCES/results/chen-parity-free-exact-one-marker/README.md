# Chen’s parity-free exact-one-marker conjecture

**Status:** Proved.

For any undirected supply graph with arbitrarily many paired
terminals, either there are as many prescribed-pair paths as
requested, using each vertex at most twice, or a vertex set
of bounded size hits all such paths. The bound is independent
of the size of the host graph and the number of demands.

This resolves the first question in Chen’s Problem 6.5. The
[prescribed-parity theorem](../chen-prescribed-parity-exact-one-marker/) answers the second question. The shared Lean package does not cover the parity-free theorem.

- [Proof](PROOF.md)
- [Fractional multicut lemma](FRACTIONAL-MULTICUT.md)
- [Sources and scope](SOURCES.md)
- [Independent review](REVIEW.md)
- [Residual-flow replay](verify.py)

## External Lean proof of the mission goal

[Half-integral packing or a bounded hitting set for a matching of prescribed pairs](../../integrations/prove2me/missions/chen-parity-free-exact-one-marker/goal.lean) · [Lean proof](../../integrations/mission-proofs/packing_or_cover.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The mission has no prescribed parity condition. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
