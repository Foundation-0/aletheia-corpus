# Erdős–Hammer convex-subset problem

**Related earlier work (note added 29 November 2026).** Nikol Savova's [`erdos-838-convex-subsets`](https://github.com/NikolSavova/erdos-838-convex-subsets), created 24 September 2026, already proves the upper coefficient one half, $`\limsup\log_2 f(N)/(\log_2 N)^2\le1/2`$. Its iterated order-type blow-ups come with exact substitution formulas for caps, cups and convex subsets. Cite it for that coefficient and the substitution counts. The binary-limit probability and the density exponent in this folder are not in it.

**Lean status:** none in the shared package.

The binary Erdős–Szekeres order-type limit has convex-subset probability $`2^{-k^2/4+O(k\log k)}`$. Balanced substitutions give a quadratic exponent of at least one half for the minimum limiting density.

The density estimate first lets the number of planar points tend to infinity at fixed subset size. [Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-838) proved that the total-count limit asked for by Erdős and J. Hammer exists and is positive. [Qin Zhao’s formalization](https://github.com/Drag0ndddd1118/jsp-000694-formalization/blob/1c3a5374356c07bbdb8499d75fa7e12dd324e2fb/JSP694/Main.lean#L622-L650) has a [passing build](https://github.com/Drag0ndddd1118/jsp-000694-formalization/actions/runs/49285846091). The lower bound below improves on the coefficient in that formalization. The finite upper coefficient of one half and its size profile were already in the repository on 24 November. [Earlier proof and attribution](https://github.com/1337isnot1337/solved-conjectures/tree/9d2f8f10/research/erdos-hammer-838) [Erdős problem 838 and its original reference](https://www.erdosproblems.com/838)

**Lower bound for the total count.** With $`f(N)`$ the minimum number of nonempty convex subsets, we obtain

```math
 \liminf_{N\to\infty}\frac{\log_2 f(N)}{(\log_2 N)^2}
 \ge\frac{1056250}{4215849}>0.25054 .
```

This improves the lower coefficient $`1/4`$ from double counting. The gap to Savova's upper coefficient $`1/2`$ remains open.

Let $`L=\log_2 N`$. The [chain-count reduction](LOWER.md) compares the minimum number of convex subsets with the minimum product of the numbers of cups and caps over all point sets. Their base-two logarithms differ by $`O(L^{3/2}\sqrt{\log L})`$. Dividing by $`L^2`$ gives the same convergence question for either minimum. [Sources, scope and author checks](LOWER-REVIEW.md) · [Research proof](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md)

**Sharp bound for trees of clusters.** Partition recursively to singletons with at most $`N^{o(1)}`$ children per node. For each child require that each point in a sibling lies above all lines through pairs in that child or below all of them. There is no balance condition, and the children may interleave in horizontal order. The minimum log count in this class is $`(1/2+o(1))L^2`$. The proof also restricts the families of clusters that an unrestricted near-minimizer can contain if the general lower coefficient is below one half. [Proof](CLUSTERS.md) · [Scope, priority and tests](CLUSTERS-REVIEW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/blob/2edeff3b0394624d645a952f948ee49927f81eef/research/erdos-hammer-838/CLUSTERS.md)

## Proofs

- [Lower bound by counting chains at two resolutions](LOWER.md)
- [The sharp coefficient for interleaved cluster trees](CLUSTERS.md)
- [Exact convex probabilities in the binary limit](BINARY-LIMIT.md)
- [Extremal density from balanced substitutions](DENSITY.md)
- [Varying templates](FLAT-SUBSTITUTION.md)
- [Earlier finite upper construction](STEEP-SUBSTITUTION.md)
- [Earlier size-profile recurrence](COUNT-PROFILE.md)

**Reproducible check.** Enumeration of planar subsets and exact limit coefficients. Run `python3 results/erdos-hammer-838/check_binary.py` from the repository root. [Verifier](check_binary.py) For the new lower bound, run `python3 results/erdos-hammer-838/check_lower.py` to verify the rational matrix certificate used in the proof. It also checks threshold counts and the numbers of inputs giving the same hull in finite configurations. [Certificate and hull checks](check_lower.py)

Run `python3 results/erdos-hammer-838/check_clusters.py` to check the marked chain lengths, their encodings and the turns when an internal chain replaces a representative. [Cluster checker](check_clusters.py)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/832) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-hammer-838).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hammer-838/BINARY-LIMIT.md).

## Prove2Me submissions

- [The actual binary order-type limit has the exact recurrence and exponent](../../integrations/prove2me/missions/erdos-hammer-838/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_84/hex_3c/Sol_Prove2MeErdosHammerConvexDensities_binary_probability.lean) · [@soup](https://prove2.me/submissions/1d3489be-8acd-4628-9ddc-61757c98f6eb) · 2026-12-18

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Minimum limiting density has decay exponent at least one half](../../integrations/prove2me/missions/erdos-hammer-838/extremal-density.lean) · [Lean proof](../../integrations/mission-proofs/extremal_density.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the decay bound for the minimum limiting density, not the binary-limit goal above. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
