# Braun–Bruegge’s minimum facet conjecture

**Proved.** Proves both global minimum clauses and a stronger sharp bound at fixed maximum matching size, with unique complete-bipartite minimizers.

- [Complete proof](PROOF.md)
- [Lean formalization of both global minimum clauses](FORMALIZATION.md)
- [Sharp bound with prescribed matching number](FIXED-MATCHING.md)
- [Exact independent enumeration checker](check.py)
- [Exhaustive independent order-six check](check_exhaustive.cpp)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #484](https://github.com/1337isnot1337/solved-conjectures/issues/484)

## Prove2Me submissions

- [Both lower bounds and the unique graph attaining equality](../../integrations/prove2me/missions/braun-bruegge-minimum-facets/goal.lean) · [Lean port](../../integrations/mission-proofs/live/braun-bruegge-minimum-facets.lean) · [@vincentmele](https://prove2.me/theorems/11101828-fde4-5802-a4fd-ec75db0ded1e?view=graph) · 2026-12-20. Port of [Solved Conjectures at 63769c62](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of the mission goal

[Sharp facet bound at a fixed matching number and its equality case](../../integrations/prove2me/missions/braun-bruegge-fixed-matching-facets/goal.lean) · [Lean proof](../../integrations/mission-proofs/sharp_matching_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This mission concerns the fixed-matching refinement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
