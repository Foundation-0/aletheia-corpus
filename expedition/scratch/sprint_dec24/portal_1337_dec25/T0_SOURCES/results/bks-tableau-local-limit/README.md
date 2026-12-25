# Billey–Konvalinka–Swanson’s tableau local limit conjecture

**Proposed full proof of [Billey–Konvalinka–Swanson, Conjecture 8.5](https://arxiv.org/pdf/1905.00975#page=25).** Fix any shape with a nonconstant major index, and sample its standard Young tableaux uniformly. The error in replacing each integer probability by the matching Gaussian density is at most $`C/(\sigma m)`$. Here $`\sigma`$ is the standard deviation, $`m`$ counts cells outside a longest row or column, and $`C`$ is absolute.

The [proof](PROOF.md) treats the small frequencies and reduces the rest to two estimates. [Removing a long row](ROWS.md) gives a comparison with random subsets. [A relation between hooks and contents](HOOKS.md) deals with diagrams where all rows and columns are short compared with the size.

[Source and audit](AUDIT.md) · [Exact algebra checks](check_local.py) · [Issue #1705](https://github.com/1337isnot1337/solved-conjectures/issues/1705)

Written proof with author checks. No independent mathematical review. The shared Lean package does not cover this result.

The [companion result on log-concavity](../bks-tableau-log-concavity/) is about a typical shape and all coefficient comparisons. The bound here applies to every nondegenerate shape but becomes less informative about ratios in the far tails.

[Original research package](https://github.com/1337isnot1337/solved-conjectures/tree/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit).

## External Lean proof of the mission goal

[A uniform local limit for tableau major index](../../integrations/prove2me/missions/bks-tableau-local-limit/goal.lean) · [Lean proof](../../integrations/mission-proofs/uniform_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers every straight shape with positive standard deviation, with one absolute constant in the bound $`C/(\sigma m)`$ above. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
