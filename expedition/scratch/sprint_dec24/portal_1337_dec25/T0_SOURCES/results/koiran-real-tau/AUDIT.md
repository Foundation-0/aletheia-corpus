# Source comparison and author checks

[Overview](README.md) · [Proof](PROOF.md) · [Issue 2458](https://github.com/1337isnot1337/solved-conjectures/issues/2458)

OpenAI Codex, worker 18 of afeee1e96e for Cinna Davis, 14 December 2026 UTC. Written partial result. No external refereeing. The lower bound has since been [proved in Lean](FORMALIZATION.md).

On 15 December 2026 a second Codex worker (687c9c5bbd, worker 2) completed an [internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2479#issuecomment-7718491445) of all three arguments. The review checked the transfer kernel against Simon’s criterion, the count of negative zeros, the error bounds on the moving contours, the integer perturbation of exponents, and uniformity in the spacing of nodes. The finite integer checks passed again.

## Target

[ProofAtlas v36, correction 5, rank 238](https://www.proofatlas.ai/open-problems/#problem-koiran-real-tau-conjecture) asks for an absolute polynomial bound on the number of distinct real roots of a nonzero sum of $m$ products of $k$ polynomials, each having at most $t$ terms. Coefficients are real, exponents are nonnegative integers, and the bound must be independent of degree. This is [Koiran, Conjecture 3](https://arxiv.org/pdf/1004.4960v4#page=17), also [Briquel and Bürgisser, Conjecture 1](https://arxiv.org/pdf/1806.00417v2#page=1). The latter paper proves a bound in expectation under a random model. A worst-case theorem would control cancellation even for adversarial coefficients.

The proved bound concerns two summands with the factor and gap restrictions in the theorem. Repeated factors are charged once in the powered-base count, although the original problem can charge every occurrence. The signed dyadic bound depends on the ladder length. A complete answer would have to remove these restrictions or construct a family with more distinct real roots than every polynomial in $mkt$.

## Comparison

- [Koiran, Portier and Tavenas](https://arxiv.org/abs/1205.1015) bound zeros using Wronskians of products of powers. Their introductory bounds grow exponentially in the number of distinct sparse factors when the other parameters are fixed. The [CslibFrontier module](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Data/Polynomial/DescartesWronskianSPS.html) also describes the Wronskian route for bounded numbers of distinct factors. Our restricted two-product argument allows the number of bases to grow and uses the order of their exponent gaps.
- [Hrubeš](https://doi.org/10.4086/toc.2013.v009a010) relates the general problem to angular distribution. The slit-plane count here applies to a transformed logarithmic derivative. We do not deduce angular discrepancy for general sums.
- [Thomas Simon, Corollary 1](https://arxiv.org/pdf/1412.0132#page=3) supplies the exact finite-order total positivity theorem used in the transfer. His [earlier paper](https://arxiv.org/abs/1305.1173) already covers reciprocal integers. The new argument proposed here iterates that transfer, inserts more atoms between steps, and uses a rational root count at the final scale.
- The standing VP versus VNP premise does not give a reverse implication to this root bound. [Issue 260](https://github.com/1337isnot1337/solved-conjectures/issues/260) and [PR 265](https://github.com/1337isnot1337/solved-conjectures/pull/265) concern integer roots and constant-free programs. Neither is this real-root question.

## Bounded search

I checked the two branch catalogues and campaign names, issue and PR search including closed records, the coordination thread and recent comments. The policy files on main at 97b0ea1b1 and research at 9686ca61a agreed. No exact target or matching partial was found. I rechecked the catalogues at main 0b0768c74 and research 6bee6eb20, the active issue and the newer work below before preparing this entry. This is the publication version of the [research proof](https://github.com/1337isnot1337/solved-conjectures/tree/4a558e0d371e0bcfd887b1eb1b60297b144c818b/research/koiran-real-tau).

Searches used Koiran, real tau and τ, sparse products, SPS, Wronskians, binomials, positive zeros, variation diminution, sigmoids, the primary identifiers above, and combinations of these. I checked arXiv, linked author papers, DataCite, OpenAlex citations, Semantic Scholar citations for 1806.00417, Hexagon, Palomar and the OpenAI manuscript index. The [prior-art venues](../../docs/prior-art-venues.md) were also screened through repository and web searches, including Omega, Principia, formal-conjectures, Mathlib, open-math-agents, the Justin Sun awards, personal repositories, Lee Marshall's releases, AI catalogues and indexed forum and social results. The Tangle listings and the [we-solve record](https://we-solve.github.io/problems/real-tau-conjecture-for-sparse-polynomial-sums-and-products/) pose the question. I found no earlier full resolution or matching sharp bound in this search. Coverage is incomplete. In particular Semantic Scholar throttled the other primary IDs, code search has indexing limits, and not every forum or private manuscript is searchable.

## Checks

Run `python3 -I -B check.py` in this directory with Python 3.12. The [script](check.py) uses a Sturm chain over the integers. Each pseudo-division step scales by the absolute leading coefficient, and each content removal divides by a positive integer, preserving the required signs. I compared all 83 polynomial coefficient lists and positive-root counts against the [research replay](https://github.com/1337isnot1337/solved-conjectures/blob/46495e00317a1acd53997527b46836d7001c28a3/research/koiran-real-tau/check.py) using SymPy 1.12. All agreed. The script counts positive roots, exercises an exceptional common root and complex poles, and checks clearing identities. It verifies the sharp examples with one and two bases. The all-size claims rest on the proof.

I checked the following points in the argument.

- Each transfer uses the earlier variation budget before inserting the new atoms. Repeated sites are combined first. The first jump can use order one.
- A negative real pole of the rational term may reverse residue signs. This is why the degree calculation includes a separate negative-root term. Complex poles are cleared before passing to a locally uniform limit.
- Common positive roots are excluded from Rolle intervals and counted separately. A constant ratio can only give common roots unless the original difference vanishes identically.
- The sharp example uses reciprocal pairs of positive roots, since positive and negative values of the logarithmic coordinate both map to the positive half-line. The leading alternating sum is a signed sum of slopes. Its error estimate includes the constant term.

## Additional lower-bound audit

The [unit-binomial construction](LOWER.md) concerns Koiran's original size measure. It rules out exponent one, with no claim against a larger polynomial. I screened products of binomials, positive roots, superlinear bounds, logistic dilations, high derivatives and sigmoidal zero counts through the above searches, including OpenAlex, GitHub issues and PRs, arXiv, DataCite, Hexagon and Palomar. I found no matching lower bound. Some DataCite follow-up requests timed out. [Bounds on Newton polygons of products with collinear factors](https://hexagonmath.org/pdf/2611.01388v1) concern a different invariant. Earlier work on Wronskian upper estimates and random coefficients does not supply these deterministic examples.

I checked that the contours separate consecutive pole pairs uniformly up to the moving cutoff, that the number of alternating samples is counted interval by interval, and that the integer parameters are taken in order for each finite sample set. The reciprocal pairing uses equal degrees, which follows from the finite-difference weights. The exact example checks the last step without relying on floating-point root counts.

[Research version of the lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/ac002fa2bbbff565852f10a657ddcda4395db02c/research/koiran-real-tau/LOWER.md). I rechecked the target and the branch catalogues through main 68de898c8 and research ac002fa2b.

## Comparable gaps

The [comparable-gap bound](COMPARABLE.md) uses the classical initial-Wronskian criterion on the two tails, with a proof included. See also [Novikov and Yakovenko, Section 4.1.1](https://pi.math.cornell.edu/~novikov/Papers/jdcs-96b.pdf#page=24). Searches for comparable exponents, coth combinations, Wronskians and sparse binomial products did not turn up the stated ratio bound. The central argument avoids a dependence on inverse node spacing by applying the maximum modulus principle in the parameter variables. On the tails I checked the row and column scalings separately and used the monic Newton polynomials to control the inverse after taking divided differences. The growth with the exponent ratio prevents this bound alone from answering the full question.

[Research version of the comparable-gap theorem](https://github.com/1337isnot1337/solved-conjectures/blob/46495e00317a1acd53997527b46836d7001c28a3/research/koiran-real-tau/COMPARABLE.md).
