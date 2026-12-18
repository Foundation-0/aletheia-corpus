# Unit circles through three points

**Partial results on [Erdős problem 104](https://www.erdosproblems.com/104).** Let $`U(P)`$ count the distinct unit circles through at least three points of a planar set $`P`$ of size $`n`$. Erdős asked whether $`U(P)=o(n^2)`$ for arbitrary $`P`$. Later work gives an affirmative answer.

**Later work on the general question.** [ThVerg’s Lean proof](https://github.com/ThVerg/erdos-101-102-104-588-655-lean/blob/124784027553f41569eba2469c57f79dae1ee258/Proofs/Erdos104.lean#L6272) and a [separate accepted verification record](https://isitsolved.com/lean/receipts/e7d95638fb12) give the unrestricted subquadratic conclusion. That conclusion alone does not imply the stronger exponents below. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

The following two bounds apply when the configuration has some algebraic structure. The curves may depend on the configuration, have singularities or consist of several components.

## Two points on a curve

Fix a curve of degree at most $`D`$ and allow $`P`$ to be arbitrary. The number of unit circles through at least three points of $`P`$ with **at least two** on the curve is

```math
 O_{D,\epsilon}(n^{15/8+\epsilon})
```

for every $`\epsilon>0`$. More generally the two points can be drawn from two separately prescribed bounded-degree curves. [Proof with a free third site](TWO-SITES.md).

For example, take any $`n`$ points in the plane and mark the ones on an ellipse. The estimate counts the circles determined by two marked points and any third point, even when most of the set lies off the ellipse.

The proof studies two witnesses with a common marked point. As this point varies, the other two marked points trace a curve in a pair of scalar coordinates. Positions where a marked point and a free point are antipodal force a bound on how many pairs of free points can produce the same trace.

## All points on a curve

If $`P`$ lies on the zero set of a nonzero polynomial of degree $`D\ge 1`$, the [three-supported-site proof](ALGEBRAIC.md) gives

```math
 U(P)\ll_D n^{12/7},\qquad U(P)\ll D^{39/2} n^{11/6}.
```

A tangency with only one of the three selected sites ramifying rules out a local additive relation between their parameters. This permits the use of the Elekes–Szabó estimates.

There is also a [covering consequence](ALGEBRAIC.md#covering-by-many-curves). If $`m`$ curves of individual degree at most $`d`$ cover all the sites, then $`U(P)\ll_d m^{9/7}n^{12/7}`$. Thus for fixed $`d`$ the original little-oh conclusion follows if $`m=o(n^{2/9})`$, even with $`o(n)`$ additional sites outside the cover. We do not know how to extract such a cover from an arbitrary hypothetical counterexample.

## Evidence and scope

These are written proofs with no Lean formalization. The three-supported-site proof received independent internal AI review. The two-supported-site proof has an author check. Neither has external refereeing. [Review and checks](REVIEW.md) · [Primary source and comparisons](SOURCES.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1355).
