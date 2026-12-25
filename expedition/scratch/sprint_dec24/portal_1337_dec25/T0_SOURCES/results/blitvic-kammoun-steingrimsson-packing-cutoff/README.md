# Blitvić–Kammoun–Steingrímsson packing cutoff question

**Lean status:** none in the shared package.

For every $`L\ge2`$, two patterns of length $`3L+1`$ at the same overlap have identical packing counts through $`L`$ occurrences and different counts at $`L+1`$. This rules out every absolute cutoff. Whether a small cutoff depending on pattern length suffices remains open. [Part I, §7, item 8](https://arxiv.org/pdf/2610.29846v1)

[Delayed-divergence proof](PROOF.md) · [Independent review and sources](AUDIT.md) · [Window-count verifier](check.py) · [Tracking issue #374](https://github.com/1337isnot1337/solved-conjectures/issues/374)

If you use this result, please credit the problem authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blitvic-kammoun-steingrimsson-packing-cutoff/PROOF.md).

## External Lean proof of the mission goal

[Agreement through L and exact divergence at L+1](../../integrations/prove2me/missions/blitvic-kammoun-steingrimsson-packing-cutoff/goal.lean) · [Lean proof](../../integrations/mission-proofs/delayed_divergence.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
