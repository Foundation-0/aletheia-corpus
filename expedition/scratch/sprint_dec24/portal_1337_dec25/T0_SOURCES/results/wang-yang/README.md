# Wang–Yang's conjecture

**Prior work.** The failure of Conjecture 1.10 follows from Domingos S. P. Salazar, [arXiv:2607.09868](https://arxiv.org/abs/2607.09868), 10 July 2026, §7.3, which answers the open problem that Wang and Yang pose after the conjecture: by the proof of his Theorem 7.3, completely monotone coefficients would make the generating function positive on the real line, while Hardy's theorem gives it real zeros. Salazar does not state this consequence. Cite that paper for the implication. This page records a later derivation first posted on 20 November 2026, with a stronger fixed-index sign oscillation. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

Disproof of the author-manuscript Conjecture 1.10: for every fixed coefficient index, the signed forward differences of the Xi coefficients have infinitely many values of each strict sign. Final journal wording has not been checked; the adjacent logarithmic conjecture is separate.

**Review.** The proof passed internal review. The shared Lean package does not cover this result, and there is no claim of exclusive priority.

- [Full proof and original independent reviews](PROOF.md)
- [Publication audit and provenance](AUDIT.md)
- [Discovery issue #138](https://github.com/1337isnot1337/solved-conjectures/issues/138)

Primary source: [Wang–Yang, *Laguerre inequalities and complete monotonicity for the Riemann Xi-function and the partition function*, author manuscript, Conjecture 1.10](https://cfc.nankai.edu.cn/_upload/article/files/81/18/f83d37e449ebaf1b2f4141fa59be/9323c2fc-4d6a-4610-a747-1bd985a7be41.pdf).

## External Lean proof of the mission goal

[Infinite occurrences of each strict sign at every coefficient index](../../integrations/prove2me/missions/wang-yang/goal.lean) · [Lean proof](../../integrations/mission-proofs/fixed_index_oscillation.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This shows that for every fixed coefficient index the signed forward differences take each strict sign infinitely often, which refutes the author-manuscript Conjecture 1.10. Earlier work already implied that refutation, as the note at the top of this page explains. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
