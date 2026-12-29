# A nontrivial cycle-Wilf equivalence

**Full affirmative answer** to [Elizalde–Quail–Rombach, Question 7.1](https://arxiv.org/html/2612.29990v1#S7). The distinct patterns `(1)(2,3,4,6,5)` and `(1)(2,3,6,5,4)` have equally many cycle-avoiders for every size, but are unrelated by the trivial symmetries.

For a single cycle C on [k], k ≥ 2, let C̄ reverse numerical ranks, and define L(C) by increasing all labels by one and adjoining (1). We prove the stronger fact that L(C) and L(C̄) are cycle-Wilf equivalent by an involution preserving all cycle supports.

In a host permutation, for each cycle support B put m = min([n] ∖ B), taking m = +∞ if the complement is empty, and T = {b ∈ B : b > m}. By [Definition 2.1](https://arxiv.org/html/2612.29990v1#S2.SS1), the long cycle of an L(C) occurrence can be taken from B exactly when a circular subsequence using k labels of T standardizes to C. Necessity follows from the existence of a smaller selected label in another cycle. For sufficiency keep m alone in its cycle, deleting its other entries. Deleting labels cannot split a host cycle.

Replace the labels of T in the circular word on B by their order-reversed mates and fix all other labels, for every B. This is independent of the starting positions of the circular words. The supports, and hence the sets T, are unchanged, so the map is involutive. On any chosen k labels of T the map reverses their relative ranks. Thus a circular subsequence standardizing to C becomes one standardizing to C̄, and the occurrence criterion yields the required bijection on avoiders, for every n.

For C = (1,2,3,5,4), its complement is (1,2,5,4,3) up to rotation. Lifting gives the pair above. Reverse-complementation, with or without inversion, moves the unique fixed point from 1 to 6, and neither the first long cycle nor its inverse (2,5,6,4,3) equals the second.

[LaTeX article](CycleWilfNontrivial.tex) · [Independent exact checker](check-cycle-wilf.js). The checker verifies the correspondence for each of the 46,234 host permutations of sizes 0–8 using direct pattern restrictions; common avoidance counts at n = 6,7,8 are 719, 5003, 39435. The computer check is not needed for the proof. AI-assisted written proof, independently audited; not human-refereed or Lean-formalized.

Follow-up: [Adding any number of smallest singletons preserves and reflects cycle-Wilf equivalence](CycleWilfSingletonLift.md).
