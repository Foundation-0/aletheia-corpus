# Lean formalization of the degree bound for intersecting families

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3781) with Claude Opus 5.6.

The theorem of the [written proof](PROOF.md), the example at $`n=2k+1`$ and the absolute constant for all ranks are proved in Lean, with no unproved hypothesis. The [main module](../../lean/Conjectures/IntersectingFamilyDegree.lean) contains the definitions of the degree sequence and the final theorems. The steps of the proof are in the submodules listed below. All declarations are in the namespace `IntersectingFamilyDegree`.

## Definitions

- `degree F i` is the number of members of the finite family `F` that contain the point `i`.
- `degreeSeq F` is the list of the degrees of all points of `Fin n`, sorted in decreasing order with ties. `nthDegree F j` is its $`j`$-th entry, counted from one. It is zero if $`j`$ exceeds $`n`$, which does not happen in the range of the theorem.
- `lt_nthDegree_iff` confirms the meaning. For $`j\ge1`$, the $`j`$-th largest degree exceeds $`B`$ exactly if at least $`j`$ points have degree above $`B`$.
- A family of $`k`$-sets is a subset of Mathlib's `Finset.powersetCard k univ`. Intersecting is Mathlib's `Set.Intersecting`, which says that no two members are disjoint.
- `fullStar k z` consists of all $`k`$-sets that contain `z`. `gapFamily k z A` consists of all $`k`$-subsets of `A` and all $`k`$-sets through `z` that meet each of these subsets.

## Theorems

- `degree_bound`: there is a $`k_0`$ such that for all $`k\ge k_0`$ and all $`n\ge2k+2`$, every intersecting family of $`k`$-subsets of an $`n`$-set satisfies

```math
d_{k+2}\le\binom{n-2}{k-2}.
```

- `nthDegree_fullStar`: for $`k\ge2`$ and $`n\ge2k+2`$ a full star is an intersecting family of $`k`$-sets and attains equality.
- `bound_fails`: let $`k\ge4`$ and $`n=2k+1`$. If `A` has $`k+1`$ points and does not contain `z`, then `gapFamily k z A` is intersecting and its $`(k+2)`$-nd largest degree is greater than the bound. `bound_fails_of_three_le` includes $`k=3`$. The exact degrees are in `degree_gapFamily` and `degree_gapFamily_center`. A point of `A` has degree $`\binom{2k-1}{k-2}+1`$ and `z` has degree $`\binom{2k}{k-1}-k^2`$.
- `bound_fails_eventually`: for every sufficiently large $`k`$ some intersecting family with $`n=2k+1`$ violates the bound. The proof takes four as the threshold.
- `exists_absolute_constant`: there is an $`M`$ such that the bound holds for all $`k\ge1`$ and all $`n\ge2k+M`$. For $`k=1`$ the right side is zero by convention.
- `designFamily_exceeds`: the example of Huang and Rao with $`k=4`$ and $`n=10`$ is an intersecting family whose sixth largest degree is 30, above the bound 28. `three_le_of_absolute_constant` deduces that every $`M`$ as above is at least three.

## Differences from the written proof

The written proof cites several published theorems. The Lean proof uses the Kruskal–Katona and Erdős–Ko–Rado theorems from Mathlib and proves substitutes for the others.

- Huang and Rao's bound for $`n\gt12k`$ is replaced by `large_range`, which treats $`n\ge300k`$. It exchanges points outside the set `T` of $`k+2`$ points of large degree for points of `T`, and then applies the theorem for rank $`\lfloor k/2\rfloor`$ on `T`.
- `linear_range` treats $`2k+2\le n\le ck`$ for any fixed $`c`$, following the written proof.
- The theorem of O'Donnell and Wimmer on influences is replaced by `third_component`. This is a bound for the component of degree three, and it rests on a fourth moment estimate for harmonic polynomials.
- The entropy estimate in Section 5 is replaced by a generating function bound.
- Frankl and Wang's bound for small ranks is replaced by `Counterexample.absurd_of_cube`, which excludes counterexamples with $`k\ge2`$ and $`n\ge k^3+2`$.

The proof does not compute $`k_0`$ or $`M`$. The question whether $`M=3`$ is enough for all ranks, which the written note leaves open, is not covered. The counterexamples of Huang and Rao with $`k=5`$ and $`k=7`$, which the note only quotes, are not formalized either.

## Submodules

- [Shadow](../../lean/Conjectures/IntersectingFamilyDegree/Shadow.lean), [Numeric](../../lean/Conjectures/IntersectingFamilyDegree/Numeric.lean) and [Upper](../../lean/Conjectures/IntersectingFamilyDegree/Upper.lean): shadows and binomial coefficients.
- [Deficit](../../lean/Conjectures/IntersectingFamilyDegree/Deficit.lean): the size of a counterexample, Section 1.
- [Slice](../../lean/Conjectures/IntersectingFamilyDegree/Slice.lean) and [Spectral](../../lean/Conjectures/IntersectingFamilyDegree/Spectral.lean): the disjointness operator, Section 2.
- [Layers](../../lean/Conjectures/IntersectingFamilyDegree/Layers.lean), [Hyper](../../lean/Conjectures/IntersectingFamilyDegree/Hyper.lean) and [Influence](../../lean/Conjectures/IntersectingFamilyDegree/Influence.lean): the estimates for a bounded gap, Section 3.
- [Profile](../../lean/Conjectures/IntersectingFamilyDegree/Profile.lean), [Limits](../../lean/Conjectures/IntersectingFamilyDegree/Limits.lean) and [Stability](../../lean/Conjectures/IntersectingFamilyDegree/Stability.lean): the limit argument that finds the point contained in almost all members.
- [ExceptionCounts](../../lean/Conjectures/IntersectingFamilyDegree/ExceptionCounts.lean), [Exceptions](../../lean/Conjectures/IntersectingFamilyDegree/Exceptions.lean) and [Linear](../../lean/Conjectures/IntersectingFamilyDegree/Linear.lean): the exceptions, Sections 4 to 6, and the linear range.
- [Shift](../../lean/Conjectures/IntersectingFamilyDegree/Shift.lean) and [Large](../../lean/Conjectures/IntersectingFamilyDegree/Large.lean): the range $`n\ge300k`$.
- [FixedRank](../../lean/Conjectures/IntersectingFamilyDegree/FixedRank.lean): the small ranks.
- [Examples](../../lean/Conjectures/IntersectingFamilyDegree/Examples.lean): the full star and the example with $`n=2k+1`$.
