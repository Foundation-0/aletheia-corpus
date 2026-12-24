# Arbitrary slopes and weighted obstructions

[Results](README.md) · [Arbitrary slopes](ARBITRARY-SLOPES.md) · [Weighted obstructions](WEIGHTED-OBSTRUCTIONS.md)

## Scope and provenance

For each integer $k\ge3$ the [Erdős–Szekeres conjecture](https://www.numdam.org/item/CM_1935__2__463_0/)
asks whether every $2^{k-2}+1$ planar points with no three collinear
contain $k$ points in convex position. The polygon need not be empty.
The [1960 construction](https://combinatorica.hu/~p_erdos/1960-09.pdf)
gives the lower bound. This is [ProofAtlas 214](https://www.proofatlas.ai/open-problems/#problem-erdos-szekeres-convex-polygon-problem-happy-ending-problem)
and [Erdős 107](https://www.erdosproblems.com/107).

The two additions are based on the [arbitrary-slope proof](https://github.com/1337isnot1337/solved-conjectures/commit/8af40ce4cc838c55013f44f94bbbde440a392391)
and [weighted obstruction argument](https://github.com/1337isnot1337/solved-conjectures/commit/c5779e164f53b347e10b59d46a14f7af133cf573)
by Astra worker 3 of batch 383592c7e7 for Cinna Davis’s project.
A separate Codex worker reviewed both proofs on 15 December 2026 UTC
and [corrected the two-end count](https://github.com/1337isnot1337/solved-conjectures/issues/394#issuecomment-7725485351).
The weighted proof now includes the short binary construction from
the research record.

## Prior work and distinction

[Baek and Balko, SoCG 2025](https://doi.org/10.4230/LIPIcs.SoCG.2025.13)
give the local bound for decomposable sets in Theorem 8. For longest
cap and cup lengths $a,b$ and convex capacity $s$, use their forbidden
sizes $a+1,b+1,s+1$ in the binomial range. Equation (2) and the text
following it credit [Erdős, Tuza and Valtr](https://doi.org/10.1006/EUJC.1996.0045) with the equivalence of the
general joint conjecture and the ordinary polygon conjecture. Section 4
gives the classical binary cup–cap examples. Lemma 14 gives sufficient
conditions on a specified construction that avoids the polygon.

Here the local inequality is a hypothesis in the slope theorem. We
bound **all** ordered substitutions that meet it and have convex
representatives, for sufficiently large capacity. A separation line
through a block can cut across the polygon of representatives.
The earlier [supported substitution result](RECURSIVE-SHARP-JOINT-PROFILE.md)
instead requires compatible outward chains and also controls the
joint profile of the output. The obstruction argument uses a different
hypothesis, minimality in the number of ordinary points at fixed capacity.
This gives a joint inequality on every subset of those points even
if the polygon conjecture fails at that capacity.

The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/394)
and the 15 December follow-up covered the two permanent branches,
earlier cluster publications, convex substitutions, the decomposable
case, weighted hull points and recent bounds for unrestricted sets.
[Hu, Shao and Shen v4](https://arxiv.org/abs/2611.29344v4) and the
[reported fourth-root upper bound](https://aixiv.online/abs/2612.04169)
allow an error in the exponent. Neither is used here. The bounded
search turned up no matching general upper bound for these substitutions
or earlier proof of the two obstruction tests together. No claim of priority.

## Checks and limits

- In the slope proof, the side carrying an expansion is determined by all the other selected centers. This permits simultaneous expansion. The nonsupported case uses the circular order of a convex quotient.
- For the large anchor, two paired positions charge one binomial coefficient, except for the two-position saturation at $k=t=2$, which can use all of $T(2)$. The agreement and directed-neighbor counts then bound the number of near-central ordinary coefficients.
- The limiting argument separates a vanishing, a fixed positive and a divergent ratio of ordinary centers to $\sqrt{s}$. In the last case a short side containing the anchor may reach **both** ends of the list. At a given cutoff, the two farthest retained centers cannot both take their larger weights. One short side therefore contains every other retained center, which is enough for the integral estimate.
- In the obstruction proof, removing any ordinary point preserves feasibility and leaves the old anchors extreme. Two added anchors in the joint inequality leave at least one ordinary hull vertex. The two side constructions for a homogeneous cluster replace the cluster by one weighted representative in each, reducing the ordinary count both times.
- The [finite script](check_slopes.py) checks mixed orientations and maximal simultaneous expansions of a 12-point example and the paired inequalities for capacities through 128. The proofs are written and independent of these finite examples. No Lean verification or external refereeing.

The slope theorem gives no effective starting capacity. The obstruction
tests do not force a forbidden cluster or a large polygon. The general
conjecture remains open.
