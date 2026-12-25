# Merlini–Sala–Sala conjecture

Unconditional refutation of the logarithmic and all-ε subpower growth conjecture for the tiny Li term: limsup |λtiny(n)|/n^(1/4)=∞. The authors’ weaker linear stability conjecture is not resolved.

**Review.** The proof passed internal review. The shared Lean package does not cover this result, and there is no claim of exclusive priority.

- [Full proof and original independent reviews](PROOF.md)
- [Publication audit and provenance](AUDIT.md)
- [Discovery issue #128](https://github.com/1337isnot1337/solved-conjectures/issues/128)

Primary source: [Merlini–Sala–Sala, arXiv:1903.06233v2, Conclusion](https://arxiv.org/pdf/1903.06233) and [arXiv:1907.01903, Introduction and equation (2)](https://arxiv.org/pdf/1907.01903).

## External Lean proof of the mission goal

[Unbounded quarter-power normalized tiny term](../../integrations/prove2me/missions/merlini-sala-sala/goal.lean) · [Lean proof](../../integrations/mission-proofs/unbounded_quarter_power_ratio.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This shows that the absolute value of the tiny Li term divided by $`n^{1/4}`$ is unbounded, which refutes the logarithmic and all-ε subpower growth conjecture. Exponents above $`1/4`$ and the authors’ weaker linear stability conjecture are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
