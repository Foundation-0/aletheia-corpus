# Erdős #1082(i) — a linear bound and sharp bounds for special families

**Status on 18 December 2026 — PARTIAL_UNSOLVED.** I found no counterexample and did not prove the conjecture for arbitrary sets. My strongest unrestricted result is a proposed proof that, for \(n\ge4\) with no three points collinear,
\[
 \boxed{\displaystyle D(P)>\frac{1009}{3000}n=
                 \left(\frac13+\frac3{1000}\right)n.}
\]
Here \(D(P)\) counts the different positive distances over all unordered pairs. The strict inequality gives the integer bound \(\lfloor1009n/3000\rfloor+1\). The other main result is a proof of the sharp \(\lfloor n/2\rfloor\) bound on **any two concentric circles**, with arbitrary angular subsets and radii. The proofs are in the linked files. They have internal checks and partial Lean verification, and have not received independent human review.

The proposed linear bound still gives only seven at \(n=20\). The sharp conjecture at that order requires ten. Even with the reported small-order classifications, **20 points with nine distances remain unresolved here**.

## The target and earlier work

I read the [prior brief](../../BRIEF_full_solve_1082_fusion.md), [receipt](../../full_solve_1082_receipt.txt) and [report](../full_solve_1082/REPORT.md) before investigating. I checked the wording directly on the [problem page](https://www.erdosproblems.com/1082). The [retrieval record](sources/retrievals.tsv) identifies the versions of the page and downloaded papers by SHA-256. For \(n\) planar points with no collinear triple the first question asks whether \(D(P)\ge\lfloor n/2\rfloor\). The separate question about a single pin is false. A regular polygon attains the global bound. Counting positive squared distances is equivalent since squaring is injective on positive reals. A violation with \(k\) distances yields a subset of \(2k+2\) points with at most \(k\) distances. Thus the first three even orders of interest have budgets 9, 10 and 11.

- [Henriksson, 31 October](https://zenodo.org/records/23845779) reports minima eight at sizes 16 and 17 and nine at 18 and 19. Together with the earlier small cases this gives the reported frontier through 19. I did not recertify these computations. The previous investigation excluded regular prime \(p\)-gons for \(p>k,\ p\ge5\), 125 regular-core cases and 880 saturated-grid orbits under all affine metrics. I did not rerun either scan.
- [Ágoston and Bhowmick](https://arxiv.org/abs/2611.25148) prove \(D(P)>n/3\) for \(n\ge4\). [Bhowmick](https://hal.science/hal-05864246/document) gives the stronger uniform coefficient \(1/3+1/4400\) and asymptotic gain \(1197/5000000\). The weighted proof below builds on that paper's centroid and defect arguments. Its proposed gain \(3/1000\) is larger than both. I have not established priority against every other source.
- [Wu and Peng](https://hexagonmath.org/pdf/2612.00264v1) obtain the half-bound on average for rational coordinates. [Shmalo](https://zenodo.org/records/24732989) studies circles nearly saturating the budget and a limitation of abstract isosceles counting. [Yu](https://zenodo.org/records/24730420) gives a sufficient condition on the size of one concyclic subset, including any fixed positive fraction for sufficiently large \(n\). The two-circle theorem below covers two arbitrary concentric layers at every size. Yu's [ordering result for #217](https://zenodo.org/records/24732329) has an additional no-four-concyclic assumption. No unrestricted solution turned up in the problem page, preprints or catalogue searches I checked.

## Why the general coefficient improves

The full proof is [A lower bound using all apices and a subset of targets](hull/BOUND.md). A [shorter proof with four thresholds](hull/PROJECTION.md) gives \(67n/200\).

The incidence array has one row per pin and one column per **global** distance. Its row entries \(m\) count targets on the corresponding circles. The number of isosceles triples with a marked apex is \(\sum\binom m2\). Each unordered base has at most two apices on its perpendicular bisector. Near equality in the resulting one-third bound, almost all entries must be close to three. In particular the total excess \(\sum(m-3)_+\) is small. Counting empty diameter entries at non-hull points further reduces the available excess.

The additional constraint comes from Euclidean geometry. Restrict the base endpoints to a subset \(G\) selected for small row excess, keep **every** point of \(P\) available as an apex, center \(G\), and weight each isosceles triangle by the squared length of its base. If \(x,y\in G\) are equidistant from \(p\), then
\[
 2p\cdot(x-y)=|x|^2-|y|^2 .
\]
Consequently the component of the base along the apex vector is controlled by variation in squared radii. A two-dimensional matrix estimate bounds the remaining component. Keeping all apices makes the original unused-bisector count applicable to \(G\) even when some points have been removed as targets. The resulting inequalities force too many pins to have large row excess. Sixteen rational comparisons handle every \(n\ge500\). Exact integer rounding and a finite table cover the smaller orders.

I also considered hull peeling and circle and motion incidences. With \(n\) pins there are at most \(nk\) occupied circles and exactly \(n(n-1)\) incidences. Distinct circles meet at most twice. Two targets have at most two common incident circles by the bisector property. The resulting pair count recovers the unweighted inequality. For the usual drawing with edges between successive targets on each circle, counting crossings only by pairs of circles allows order \(n^2 k^2\) crossings. With \(k\) linear this is already order \(n^4\), the scale furnished by a crossing lemma for order \(n^2\) edges on \(n\) vertices. I obtained no sharp constant from that comparison. In the motion approach, \(k\) labels require at least \(\binom{n}{2}^{2}/k\) ordered pairs of equal-length unordered edges by Cauchy. A regular odd polygon already has order \(n^3\) such pairs, so even a cubic upper estimate would need very fine constants. Peeling layers preserves the distinct-distance lower bounds on each layer, but their palettes may overlap. The weighted argument addresses this loss only near the one-third regime.

## Sharp special cases and the counterexample search

| Family | Result | Proof or evidence |
|---|---|---|
| Two concentric circles of positive radii | \(D(P)\ge\lfloor n/2\rfloor\), even allowing collinear triples | [Two circles, §§1–4](algebra/TWO_CIRCLES.md) |
| The same union with its common center | Same bound under the original no-three hypothesis | [Center corollary, §5](algebra/TWO_CIRCLES.md) |
| A real nondegenerate hyperbola, both branches allowed | Same bound for arbitrary subsets | [Ordering argument](pairs/order.md) |
| A field stable under conjugation with a prime above 2 on whose residue field conjugation acts trivially | Average pinned count at least \(n/2\), including all power-of-two cyclotomic fields | [Residue-field argument](pairs/arithmetic.md) |
| Diameter lenses and reflected pairs with bounded integer or quadratic palettes | No set of at least 20 points with at most 11 distances in the specified families | [Exact search and tables](pairs/lens.md) |

**Concentric circles.** The cross distances come from cosines of differences of the two angle sets. Failure forces the difference set to be periodic and symmetric. Kneser's and Kemperman's theorems, in [Grynkiewicz's formulation](https://www.diambri.org/Mathpdfs/kemperman-revised-draft.pdf), force equal projected self-difference sets. With several angular cosets per layer, rescaling chords would contract too many consecutive gaps in a periodic palindromic sequence. With one coset per layer, an integer-slope count treats orders at least 89. For the smaller orders a first cross-distance overlap forces an algebraic integer radius satisfying a quadratic over a cyclotomic field. The two programs certify the necessary union sizes for both parities at orders 2 through 88. This tests angular lists including partially occupied layers, without searching arbitrary extensions of a regular polygon. The center corollary implies every pin in a hypothetical counterexample must see at least three distances.

**Ordered subsets.** For \(m\ge9\), a set of at least \(2m\) points containing an ordered \(m\)-subset whose chord lengths strictly increase under interval enlargement has at least \(m\) distances. Equality in the elementary chain count would force a regular arc. The available distance ranks then force all additional points onto its regular orbit or its center. A hyperbola admits a partition into two coordinatewise monotone chains, for which a stronger version of the rank restriction works already at \(m\ge5\). This rules out unbounded families of algebraic constructions without choosing a coordinate box.

**Diameter lenses.** Fix diameter endpoints and generate every other site by its two squared distances to them. A common square class is necessary for mutual distances in the prescribed field. The programs search compatible labeled cliques using exact quadratic arithmetic. They consider all palettes contained, up to a common positive scale, in the integers 1 through 48 or in \(a+b\sqrt d\) with \(d\in\{2,3,5\}\) and integer \(|a|,|b|\le6\). With reflection symmetry in a diameter line the quadratic bound is 10. The [saved rows](pairs/certificate.jsonl) have 960 diameter choices across seven runs, 8,333 graphs and 1,341,231 edges, with zero survivors. These counts include overlap between runs. An arbitrary algebraic configuration need not have such a palette.

## Verification and limits

Run **bash replay.sh** from this directory. Each pair has independent computational implementations and shares no solver code. The harness supplies the comparison and controls. [Verification log](verification.log) records isolated Python, optimized Python and warnings-as-errors Python modes with C++ optimization levels 1, 2 and 3 and undefined-behavior checking. All three modes passed. The numerical cores use integer, rational or finite-field operations. There are no bare assertions, floating-point calculations or Python bytecode caches in the deliverable.

| Claim checked | First oracle | Second oracle | Agreement |
|---|---|---|---|
| Weighted thresholds | [Rational arithmetic](hull/fraction_check.py) | [Integer polynomials](hull/integer_check.py) | [497 rows](hull/tails.log) identical, 1,810 strict increases checked |
| Angular list inequalities | [Quotient fields](algebra/orbit_a.py) | [Explicit quadratic extensions](algebra/orbit_b.py) | 174/174 decisions, different primes and root conventions |
| Lenses | [Radical coordinates](pairs/lens.py) | [Elimination](pairs/eliminate.cpp) | All seven output lines identical down to individual graph statistics |

[Oracle A](algebra/oracle_a.log) counts 174,353 retained root tests with multiplicity, using a single representative for an irreducible quadratic. [Oracle B](algebra/oracle_b.log) tests 224,328 distinct candidate residues summed across the cases, using both conjugates. A passing test is an exclusion by reduction. A modular survivor alone would never certify a real witness.

There are 96 negative controls per mode per side. They comprise 64 lens controls, 16 overstated threshold rejections and 16 invalid orbit inputs. Nine positive lens controls and 16 accepted threshold comparisons also pass. Every compiled helper and compiler is invoked synchronously under a timeout with a five-second kill delay. The searches launch no background workers.

Lean coverage is **partial**. The following modules contain no proof holes. Their fresh checker logs report exit status zero.

| Module | Scope | Reproduction |
|---|---|---|
| [Projection](hull/Projection.lean) | Scalar implications from the stated inequalities | [Script](hull/lean.sh), [log](hull/lean.log), Lean 4.36.0 with local Mathlib |
| [TailCheck](hull/TailCheck.lean) | Kernel evaluation of the 496 small-order rows and one infinite-range row | [Script](hull/check_tails.sh), [log](hull/tailcheck.log), Lean 4.37.1 |
| [ChainRanks](pairs/ChainRanks.lean) | Interval rank rigidity and three consecutive ranks in a long ascent | [Script](pairs/check_chain.sh), [log](pairs/chain.log), Lean 4.37.1 |

The first script allows a PACKAGES override for a matching Mathlib installation. The geometric inequalities, the passage from the numerical table to the integral contradiction, the additive theorems and their application, and the search reductions still rely on written mathematics. There is no end-to-end Lean proof of the proposed general bound or of #1082.

**Remaining gap.** None of the structural hypotheses is forced by a global distance count just below half. The weighted proof needs a small excess budget. At \(n=2k+2\) its parameter \(3k/n-1\) approaches \(1/2\), far outside the certified regime. No unrestricted witness or proof is claimed.
