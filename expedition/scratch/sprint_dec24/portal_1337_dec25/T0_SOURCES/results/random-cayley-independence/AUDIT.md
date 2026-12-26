# Audit of the bounds on Cayley graphs

**Author's checks, 11 December 2026.** These are partial results. There has been no independent review or external refereeing. A later [Lean formalization](FORMALIZATION.md) covers the main theorems. The [owner’s temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies. The [research commit](https://github.com/1337isnot1337/solved-conjectures/tree/702da91b92c31c90afb404441943be0cf81340c4/research/random-cayley-independence) contains both proofs and the checks. See the [source screen](SOURCES.md) and [tracking discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1378).

## Random colours

* [Conjecture 2](https://arxiv.org/pdf/2509.02561v1#page=2) uses independent selection of inverse pairs. The two possible neighbours at a vertex for each pair justify local degree two. The identity contributes no edge. Reversing the quotient convention amounts to relabelling vertices by inversion.
* In the [rectangle argument](PROOF.md) the vector on the two parts has squared norm one. The two orientations of an edge cancel the factor two in the normalization. A prediction transcript is a list of indices **and signs**, so it decodes without knowing either side of the rectangle. No union bound over a data-dependent list of colours is used.
* Matching edges are disjoint, which gives the binomial calculation after thinning. Local degree greater than one is handled before thinning by splitting the colour classes. The resulting estimates are joined by a union bound, which allows the same sampling bits in different layers.
* For the small-multiplicity estimate the truncation is inside the expectation. For large multiplicities the error in the approximation is charged to the actual sampled edge count as well as its mean. With $`\tau=\eta/32`$, the relative term after absorption is at most $`(9+4/32)\eta/(32-4)<\eta`$. The two balanced error terms both have factors $`m^{2/3}L^{4/3}\tau^{-5/3}`$.
* For a balanced empty rectangle the area term gives exponent $3/2$. This extends the group range of [Theorem 4](https://arxiv.org/pdf/2509.02561v1#page=3) and leaves the requested exponent one open.

## Prescribed sums

* In the [construction](FORBIDDEN-SUMS.md) the list bound counts possible messages **after** the exterior bits have been fixed. The design limits the total number of table entries to $r-1$, including earlier disjoint blocks. Bad seeds have proportion at most one fifth for either input, so one surjective map suffices for the pair. The union of kernels is fixed before the inputs or translation are given.
* Corrections for three mixed-radix words have three possibilities per coordinate. The negative correction gives a fourth word in the new base, so an incoming carry of at most three remains at most three. The small factors are treated through quotients. There is no assumption that these extensions split.
* The tree is pruned from the bottom up. Each retained child has the same number of surviving leaves when its parent is processed. The first split forces distinct summands, even if later digit choices agree. The set of allowed output words contains **all** permitted profiles, so a translation cannot force a change to the constructed set.
* The threshold $K$ uses a strict inequality. If it exceeds the group size there is nothing to test. For the non-sumset application, a representation would have at least $`\sqrt{n-t}`$ inputs, since all sums including doubles are allowed. These inputs would be independent even when the graph excludes loops. The odd-order hypothesis enters only in the lower bound from [Chae and Lee](https://arxiv.org/pdf/2610.08629v2#page=2).
* The loss is subpolynomial. The stronger powers of the logarithm in [Conjectures 4.3 and 4.4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf#page=8) remain open. The balanced cyclic case is already a consequence of [Wang’s interval method](https://github.com/ShouqiaoW/erdos/blob/1b1acc32a856fa94a598b5c1bb0ae29c8086714d/788/paper.pdf).

## Independent sets under resampling, 12 December 2026

[Research version](https://github.com/1337isnot1337/solved-conjectures/commit/b8db12a4eb35378e742222b0fb5da04745250a7b) · [Proof](RESAMPLING.md) · [Checks](check_sharing.py). Author checks only, under the same owner exception. No independent review; see the [Lean scope](FORMALIZATION.md).

* In the fixed-weight argument the order of the weights is independent of the sampled colours. The rectangle estimate is used on each predetermined block. Its exceptional probability is small enough after multiplying by the square of the block size. The geometric tail is why the final bound does not depend on the number of vertices.
* For the two samples, conditioning on their common colours leaves the two fresh vectors independent. Each output uses only its own graph. This last condition rules out choosing a maximum independent set in the union and using it twice.
* The polynomial lift inverts the conditional expectation on each degree, at the cost of a bounded factor on degrees up to the stated cutoff. The check uses unnormalized centred monomials to keep every value rational. It covers 20 joint laws, 4,096 input and mask pairs, and 40 examples of projection of the empty event.
* The sharpness example concerns a second moment dominated by an event that may be rare. The unrestricted independence question remains open.

## Reproduction

Run all three commands from this directory with assertions enabled. No external Python packages are needed.

```sh
python3 -I -B check_thinning.py
python3 -I -B check_layers.py
python3 -I -B check_sharing.py
```

The first returned 384 verified binomial increments and 2,340 extremal threshold sums. The second returned 17,928 mixed-radix triples, 11,664 translated pairs of lists and 729 additions modulo nine. These tests exercise the finite calculations. The scripts do not test the probability bounds, the existence of the code or the uniform asymptotic estimates. These have written proofs, and the [Lean scope](FORMALIZATION.md) lists which are formalized.
