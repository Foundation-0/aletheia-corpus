# Kelly–Ulam: an exponential barrier in the Schur-cover case

**2026-12-16. Restricted research result for issue #1643.** In the [distinct-decoration overlap framework](NONSPLIT-SELECTOR-BARRIER.md), let ℓ be the largest matched-pruning component, b the core order, and t the number of ports. Suppose the inverse image E of the alternating action on that component contains its Schur double cover 2.A_ℓ, with the cover center in the port kernel and its quotient acting on the component in the natural way. Then

    b−t ≥ 2^(floor(ℓ/4)+1).

Thus no construction in this nonsplit subclass attains unmatched-card count o(n/log n). More precisely, for L=log₂ n its deficit is at least

    n/(4L) + (1/2)n log₂(L)/L² − O(n/L²).

This is not a bound for general nonsplit lifts, whose kernels need not contain such a cover.

## 1. Use disjoint four-letter blocks in the natural alternating action

Let r=floor(ℓ/4) and choose r disjoint four-letter blocks. On each block use the Klein four subgroup of even permutations consisting of the identity and the three double transpositions. In the Schur double cover, let z denote the nonidentity element of the kernel. Lifts of two disjoint transpositions anticommute up to z, and each chosen lift of a transposition has square either 1 (for one symmetric cover) or z (for the other), uniformly among transpositions. These are the standard Schur relations, see [Brinkman, §1](https://doi.org/10.1017/S0013091500023014); the preimage of the alternating group uses even products of the transposition lifts. Conjugating disjoint transpositions to disjoint adjacent ones gives the same commutation rule for arbitrary disjoint pairs, independent of choices of their lifts.

A lift of a double transposition therefore squares to z. On a fixed four-letter block, let p,q lift two independent generators of its Klein four. They do not commute: if they did, (pq)²=p²q²=1, whereas pq is also a lift of a nontrivial double transposition. Their commutator lies in the order-two kernel, so it is z. Across different blocks the generators commute, since each is a product of two lifted transpositions and commuting the two products contributes z four times. The subgroup H over the product of those Klein four groups has order 2^(1+2r) and quotient H/⟨z⟩ identified with a 2r-dimensional vector space over the two-element field. Its commutator form is the orthogonal direct sum of r nondegenerate alternating two-dimensional forms, one from each block. In particular the form on H/⟨z⟩ is nondegenerate.

Because z acts trivially on the entire port set but is a nonidentity core automorphism, some auxiliary vertex is moved by z. Its stabilizer P in H excludes z, hence has trivial intersection with ⟨z⟩. It maps injectively onto a subspace of H/⟨z⟩. That subspace is isotropic for the commutator form: commutators of stabilizer elements lie both in P and in ⟨z⟩, so they are trivial. An isotropic subspace of a nondegenerate alternating space of dimension 2r has dimension at most r (it is contained in its own perpendicular, whose codimension equals its dimension). Thus |P|≤2^r. The orbit of the chosen auxiliary vertex has size at least 2^(r+1), proving the claimed bound on b−t.

The actual needed hypothesis is slightly weaker than containing all of 2.A_ℓ: it is enough to contain the described lift of the product of disjoint Klein four groups, with nontrivial central z fixing the ports. The proof is a direct group-action obstruction, not a claim to determine the minimal faithful permutation degree of the cover.

## 2. Transfer to card overlap

The earlier [pruning-capacity argument](NONSPLIT-SELECTOR-BARRIER.md#counting-deficiency) gives, when no core cards are shared,

    D ≥ n/ℓ+(1−1/ℓ)(b−t).

For ℓ≥2, the new bound on b−t implies

    D ≥ n/ℓ + (1/2)·2^(ℓ/4).

To minimize the right-hand side over positive real x in place of ℓ, consider f(x)=n/x+(1/2)2^(x/4). It is strictly convex and its derivative changes sign once. At x=4L−8 log₂ L+c with bounded c, the exponential in the derivative equals 2^(c/4)n/L², while n/x²=(1/16+o(1))n/L². Fixed sufficiently negative and positive choices of c bracket the zero of the derivative for all sufficiently large n. Thus the minimizer is x=4L−8 log₂ L+O(1). At that point

    n/x = n/(4L) + (1/2)n log₂(L)/L² + O(n/L²).

Dropping the nonnegative exponential term there gives the stated lower bound. The integer restriction on ℓ can only increase the minimum. The earlier quadratic obstruction still applies in nonsplit regimes not covered by this group hypothesis.

## Prior art and scope

The double-cover presentation and the use of a point stabilizer avoiding the center are standard; see [Brinkman](https://doi.org/10.1017/S0013091500023014). [Guralnick–Liebeck](https://arxiv.org/abs/1710.10838) give lower bounds for arbitrary nonsplit extensions of alternating groups, which do not assume the displayed Schur subgroup. [Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the earlier parity-based overlap mechanism. The contribution here is the explicit four-block obstruction in the parity selector and its conversion to an unmatched-card bound; priority for the underlying group bound is not asserted. Direct written audit only, no independent review or formal verification. This does not resolve Kelly–Ulam or rule out polynomial-size selectors with other nonsplit kernels.
