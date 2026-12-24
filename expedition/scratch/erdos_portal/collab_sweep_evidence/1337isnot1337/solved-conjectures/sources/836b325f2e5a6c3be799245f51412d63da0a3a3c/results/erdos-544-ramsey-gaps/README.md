# Erdős–Sós on gaps between triangle Ramsey numbers

**Lean status:** full. The four-vertex construction proves R(3, k + 1) − R(3, k) ≥ 4 for every k ≥ 4. This is the published lower bound. Unbounded gaps remain open here. [Lean source](../../lean/Conjectures/RamseyGapFour.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#ramseygapfour)

**Partial theorem.** For every integer $`k\ge4`$,

```math
R(3,k+1)-R(3,k)\ge4.
```

The constant is best possible over this whole range because the gap from $`k=5`$ to $`k=6`$ is four. [Erdős and Sós](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=3) asked whether the gaps tend to infinity. That limit remains open here.

The key step replaces a four-cycle by the eight-vertex Wagner graph. Each outside vertex that saw opposite corners now sees three vertices in the replacement. The two omitted contacts are chosen so that every independent set projects back with a loss of at most one vertex. When there is no four-cycle, deleting a vertex separates the neighborhoods of its neighbors.

- [Proof, including the seven attachment rules](PROOF.md)
- [Sources, attribution and author review](REVIEW.md)
- [Finite checks of the two constructions](check_four.py)
- [Tracking issue #1486](https://github.com/1337isnot1337/solved-conjectures/issues/1486) and [Erdős Problem 544](https://www.erdosproblems.com/544)

Written proof with author-side checks. No independent mathematical review or external refereeing.
