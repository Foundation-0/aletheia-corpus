# Removable matchings in 3-connected cubic graphs

Mikita Aharodni · External submission for mathematical review · 14 December 2026

[Chu and Fujita, Problem 5.2, p. 13](https://arxiv.org/pdf/2612.16664v1#page=13) ask whether one can improve the linear coefficient 1/3 by a fixed positive amount for sufficiently large 3-connected cubic graphs. All selected edges must be deleted simultaneously.

## Proposed answer

Let G be a finite simple 3-vertex-connected cubic graph on n vertices. For any prescribed edge e, there is a matching M avoiding e such that G − M is 2-vertex-connected and

```math
|M| \geq \left\lceil \frac{3n+2}{8}\right\rceil .
```

This would give ε = 1/24 for every n ≥ 4. The original question does not require protecting e. The optimal coefficient remains open in this argument.

[Full proof, Theorems 1 and 2](https://github.com/qqhgdkktu/cubic-matching/blob/d345d434189a8650c291694224adaf334c2cef4d/paper/cubic-matching-en.pdf) · [LaTeX source](https://github.com/qqhgdkktu/cubic-matching/blob/d345d434189a8650c291694224adaf334c2cef4d/manuscript/cubic-matching-en.tex)

## Where to check the proof

Mark a nonempty set of s eligible edges. Write μ for the largest matching size under the deletion condition using only marked edges. The induction proves two bounds together. The general bound is 4μ ≥ s + 1. For n ≥ 6 it improves to 4μ ≥ s + 2 when the unmarked edges form a nonempty union of two matchings.

The extra unit matters when deleting a marked edge and suppressing its endpoints costs five marks. Leaving the two new edges unmarked allows the stronger bound to pay for that loss. At an essential three-edge cut, the proof caps each shore and assigns each marked cut edge to one side. The assignment depends on the change in the best internal matching when that cut edge is forced. The point I would particularly like checked is whether this assignment lets the two local matchings be combined while preserving both the count and vertex connectivity.

## Evidence and limits

- [Review record and finite checks](https://github.com/qqhgdkktu/cubic-matching/blob/d345d434189a8650c291694224adaf334c2cef4d/verification/REVIEW.md). The census covers 419 qualifying graphs through order 14 and 1,223,798 matchings. The general claim depends on the written proof.
- [Lean kernel](https://github.com/qqhgdkktu/cubic-matching/blob/d345d434189a8650c291694224adaf334c2cef4d/lean/Kernel.lean) and [audit](https://github.com/qqhgdkktu/cubic-matching/blob/d345d434189a8650c291694224adaf334c2cef4d/verification/lean.txt). The induction takes reduction data as input. The existence of valid reductions for every graph remains a written argument.
- [Reproduction commands and test sources](https://github.com/qqhgdkktu/cubic-matching/blob/d345d434189a8650c291694224adaf334c2cef4d/README.md#verification). All links refer to the same preprint revision.

I used AI in developing the argument, preparing the manuscript and checking the proof. A separate AI-assisted review is documented above. The paper has not been peer reviewed. I am submitting it for review without claiming priority or requesting a change to the solved count.
