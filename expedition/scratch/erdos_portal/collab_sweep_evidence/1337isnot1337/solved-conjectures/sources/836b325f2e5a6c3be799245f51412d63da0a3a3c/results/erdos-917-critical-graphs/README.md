# Erdős’s nine-color critical graph conjecture

**The predicted coefficient $`1/3`$ is too small.** For all sufficiently large $`n`$ there is a nine-chromatic graph on $`n`$ vertices with at least $`(2/5)n^2-O(n^{3/2})`$ edges in which deleting any edge lowers the chromatic number.

The general construction has $`k-4`$ large independent sets, completely joined in pairs. Two adjacent selectors choose different sets. An odd cycle on the rows and another on the columns force a cell in each chosen set to take the same color. If an edge between the sets is removed, the two forced cells can be placed at its endpoints. This makes every edge between sets indispensable.

[Written proof](PROOF.md) · [Source and verification record](REVIEW.md) · [Explicit coloring checks](verify.py) · [Optional SAT check](check_sat.py)

## Scope

For each fixed $`k\ge7`$ the lower coefficient is $`(k-5)/(2(k-4))`$. The nine-color case refutes the $`f_9`$ prediction on [page 28 of Erdős's 1969 paper](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2). The predicted formula for all colors together was already false. [Qiyuan Gu's construction](https://hexagonmath.org/pdf/2612.00037v1) also disproves the prediction for all multiples of three from twelve onwards. The present result does not determine the optimal coefficient, or decide the separate six-color question in [Erdős problem 917](https://www.erdosproblems.com/917).

**Lean status:** full. For every k at least seven, all sufficiently large orders admit edge-critical graphs with the stated quadratic lower coefficient and an explicit error of order three halves. At nine colors this gives 2/5 and disproves the predicted limit 1/3. A separate sequence realizes the coefficient with every proper subgraph colorable in fewer colors. The optimum and the six-color problem remain open. [Lean source](../../lean/Conjectures/Erdos917Critical.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos917critical)

If you use the construction, please credit the authors and cite [Cinna Davis's project](https://itsdavis.com/) and the [proof record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-917-critical-graphs/PROOF.md). Please credit Paul Erdős for the question and the earlier work cited in the source record.
