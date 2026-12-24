# Erdős’s bounded blocking-set problem

**Lean status:** full. For the spread model over a finite field, the blocking set meets every line including the line at infinity within the stated bound. This covers the translation-plane result only. [Lean source](../../lean/Conjectures/SpreadPlane.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#spreadplane)

Translation planes of bounded dimension over a kernel field of bounded characteristic have blocking sets meeting each line in a uniformly bounded number of points.

**External Lean proof.** [Jaaaayden’s Lean proof](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeErdosBlockingTranslationPlanes/spread_plane_bound.lean#L870) uses this project’s definitions and covers the translation-plane bound, including the line at infinity. The unrestricted question is separate. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

The bound is uniform over the extension degree and the choice of spread. The proof gives an explicit construction, including a non-Desarguesian example. The absolute bound for all finite projective planes remains open. [Erdős problem 1159 and its original references](https://www.erdosproblems.com/1159)

## Proofs

- [Spread construction and secant bound](PROOF.md)

**Reproducible check.** Line intersections and a non-Desarguesian spread example. Run `python3 results/erdos-bounded-blocking-set/check_spread.py` from the repository root. [Verifier](check_spread.py)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/803) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-bounded-blocking-set).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-bounded-blocking-set/PROOF.md).
