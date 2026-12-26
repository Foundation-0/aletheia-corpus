# Simultaneous congruences for Erdős 789

[Erdős and Straus’s problem](https://www.erdosproblems.com/789) asks how large a subset one can always select from $n$ integers if equal sums of subsets must have equal numbers of terms. The desired lower bound is a constant times $`\sqrt n`$.

**Partial result.** Consider a method of choosing several groups. Each has a common residue of additive order greater than its size, for a modulus dividing every selected integer outside the group. Arbitrary composite moduli are allowed. The method certifies admissibility. Randomizing the valuation thresholds gives a sufficient condition for square-root extraction even when each prime sees only a small part of the list at any one level.

For a fixed list of nonzero integers of absolute value at most $`k^{2k}`$, the greatest length at which the method can fail to certify $k$ positions has order

```math
 k^2\frac{\log k}{\log\log k}.
```

The height comes from [Samuel Korsky's reduction](https://drive.google.com/file/d/1w7arDZ57UIkNRGcTG1eTGdhVPeYkob3k/view). His argument gives one inequality. A construction with nested divisibility gives the matching obstruction, even on distinct positive integers.

**The full problem remains open.** The very same examples contain large admissible subsets by a separate argument using their different sizes. The obstruction also leaves room to change the integer model.

**Lean status:** none. There has been author self-review and no independent review.

[Proof](PROOF.md) · [Sources and checks](REVIEW.md) · [Finite verifier](check_extraction.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/223)

**Credit.** OpenAI Codex and Cinna Davis. If you use this result, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-789-simultaneous-congruences/PROOF.md), and credit [Erdős’s original question](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=14) and Korsky’s bound.
