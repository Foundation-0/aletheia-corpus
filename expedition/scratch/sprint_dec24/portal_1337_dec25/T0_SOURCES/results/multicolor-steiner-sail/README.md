# Multicolor Steiner triple system sail problem

**Lean status:** partial. The deterministic independence-number bound for a sail-free coloring of a linear triple system holds for each positive number of colors. The shared package does not cover the random-system density theorem or the packing results. [Lean source](../../lean/Conjectures/MulticolorSteinerSails.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#multicolorsteinersails)

For every fixed number of colors, almost every Steiner triple system has a positive density of monochromatic sails in every vertex subset of fixed positive density, simultaneously for all block colorings.

**External Lean proof.** [Jaaaayden’s Lean proof](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeMulticolorSteinerSails/linear_threshold.lean#L418) covers the deterministic upper bound. A [second external Lean proof](#external-lean-proof-of-the-mission-goal) covers the random-system statement. Neither covers the 45-color construction. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

A deterministic bound also gives nearly spanning disjoint sail packings in systems with a sufficiently small independence number. The arbitrary-host multicolor question remains open. The previously settled two-color question has a [separate proof](../steiner-triple-system-sail/PROOF.md). [Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf)

For every sufficiently large admissible order, some system admits a 45-coloring in which every monochromatic sail meets a small set in at least three points. The [sharper construction](large-modulus.md) bounds the size of the set by $`N\exp(-c\log N/\log\log N)`$ for an absolute constant $`c>0`$, where $N$ is the order. Thus the general multicolor problem cannot be settled by proving a linear packing for all hosts.

An opposite conclusion holds for systems with a common group labeling in which the pairs completing each point have few distinct differences on average. For every fixed number of colors and every $`0\lt\epsilon\lt 1`$ there is $`\rho>0`$ such that at most $`N^\rho`$ differences up to inversion on average suffice to force more than $`N^{2-\epsilon}`$ monochromatic sails and more than $`N^{1-\epsilon}`$ disjoint ones in a single color, for all large $N$. The group may be noncommutative. The [matching criterion](matchings.md) separates these special hosts from the task of treating all hosts.

## Proofs

- [Two-color shattering, bounded VC dimension and a power bound for matching cost](cells.md) · [Recursion correction and author check](https://github.com/1337isnot1337/solved-conjectures/issues/852#issuecomment-7657506168)
- [Uniformly random systems and positive sail density](random-systems.md)
- [Independence bounds and deterministic packings](PROOF.md)
- [Small sets meeting every monochromatic sail](mixed-fields.md) · [Author audit](MIXED-AUDIT.md) · [Finite checks](check_mixed.py)
- [Smaller exceptional sets with the same 45 colors](large-modulus.md) · [Checks](check_modulus.py)
- [A common abelian labeling and mixtures of sums and differences](common-labels.md) · [Checks](check_common_labels.py)
- [Triangle labels and group differences](tuple-records.md) · [Products of induced matchings](induced-products.md) · [Checks](check_products.py)
- [Source comparison, author audit and limits of the matching arguments](MATCHING-AUDIT.md)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/852) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/multicolor-steiner-sail).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and the specific source you use, such as the [random-host proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/multicolor-steiner-sail/random-systems.md) or the [45-color construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/multicolor-steiner-sail/mixed-fields.md).

## External Lean proof of the mission goal

[All colorings and all dense vertex subsets simultaneously](../../integrations/prove2me/missions/multicolor-steiner-sail/goal.lean) · [Lean proof](../../integrations/mission-proofs/random_steiner_density.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers the random-system theorem: for every fixed number of colors and every fixed density, almost every labeled Steiner triple system has a positive density of monochromatic sails in every vertex subset of at least that density, simultaneously for all block colorings. The packing results and the arbitrary-host multicolor question are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
