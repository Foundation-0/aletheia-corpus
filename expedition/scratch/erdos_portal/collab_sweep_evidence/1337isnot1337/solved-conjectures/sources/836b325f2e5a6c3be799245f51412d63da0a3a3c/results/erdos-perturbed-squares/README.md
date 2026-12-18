# Erdős’s additive irreducibility conjecture for perturbed squares

How many changes does it take to turn the squares into a sum of two sets? For a fixed sumset, at least as many as there are squares, to leading order. The constant is sharp.

**Lean status:** full. Lean proves the sharp lower limit 1, the attaining example, the sparse subsequence estimate for two infinite summands, and total primitivity with either convention for zero. [Lean source](../../lean/Conjectures/PerturbedSquaresSharp.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#perturbedsquaressharp)

Let $Q$ be the set of nonnegative integer squares. For **every** pair of sets $A,B$ of nonnegative integers with at least two members apiece,

```math
 \liminf_{X\to\infty}
 \frac{\lvert ((A+B)\triangle Q)\cap [0,X]\rvert}{\sqrt X}\ge 1.
```

The symmetric difference counts missing squares and added nonsquares together. Taking $A=Q$ and $`B=\{0,1\}`$ attains 1. When both summands are infinite, an additional conclusion holds. Along any sequence of cutoffs with only $`O(\sqrt X)`$ distinct sums through $X$, just $`o(\sqrt X)`$ of them are squares.

This proves the [1965 question of Erdős, recorded by Sárközy and Szemerédi on p. 76](https://real-j.mtak.hu/9363/1/MTA_MatematikaiLapok_1965.pdf#page=78). Changing $`o(\sqrt X)`$ elements leaves a totally primitive set, meaning no nontrivial sumset agrees with it outside finitely many exceptions. [Yip’s Conjecture 1.1](https://arxiv.org/html/2501.16620v3#S1) uses the equivalent convention for this question of omitting zero.

The [proof](PROOF.md) starts with a finite inequality valid in every abelian group. For each chosen sum, mark one cell in the addition table. The square roots of the row and column counts give weights whose differences can be controlled using the marked sums. The result bounds the number of marked cells in terms of the size of the whole sumset and the maximum multiplicity of a nonzero difference. Section 2 already gives the full original conjecture. Sections 3 and 4 prove the sharp constant.

**Verification.** Written proof with [author self-review, an alternative derivation and prior work](REVIEW.md). [Exact finite checks](check.py) exercise the combinatorial counts and rounding. There has been no independent review.

**Credit.** OpenAI Codex and Cinna Davis. [Research history and checks](https://github.com/1337isnot1337/solved-conjectures/issues/428). If you use this result, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-perturbed-squares/PROOF.md), and credit the original question above.
