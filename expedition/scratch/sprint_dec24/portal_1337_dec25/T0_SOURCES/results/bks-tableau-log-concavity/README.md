# Billey–Konvalinka–Swanson’s tableau log-concavity conjecture

**Proposed full solution of [Conjecture 8.4](https://arxiv.org/pdf/1905.00975#page=25).** For a uniformly chosen partition of $`n`$, count standard Young tableaux of that shape by major index. The probability that the resulting coefficient sequence fails log-concavity is $`\exp(-\Theta(\sqrt n))`$. In fact all interior inequalities are strict outside an exceptional set of this order.

The [proof](PROOF.md) shows that having many hooks of each short length and no very large hook suffices. The [random partition argument](SHAPES.md) verifies these conditions with exponentially small exception probability. The analytic step uses [one contour displacement near the center](CENTER.md) and [direct estimates in both tails](TAILS.md).

See the [source, checks and scope](AUDIT.md), [exact examples](check_shapes.py) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1700). Written proof with author checks. No independent review. The shared Lean package does not cover this result.

[Original research package](https://github.com/1337isnot1337/solved-conjectures/tree/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity).

## External Lean proof of the mission goal

[How often do tableau counts fail log-concavity?](../../integrations/prove2me/missions/bks-tableau-log-concavity/goal.lean) · [Lean proof](../../integrations/mission-proofs/two_sided.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This shows that there are constants $`C\gt c\gt0`$ such that, for all large $`n`$, the probability that a uniformly random partition of $`n`$ gives a major-index count sequence that fails log-concavity lies between $`e^{-C\sqrt n}`$ and $`e^{-c\sqrt n}`$. The strictness of the interior inequalities outside the exceptional set is not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
