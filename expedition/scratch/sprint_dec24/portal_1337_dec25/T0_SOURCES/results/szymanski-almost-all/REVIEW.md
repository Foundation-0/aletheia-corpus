# Sources and audit of the hypercube routing bound

Author audit dated 11 December 2026. This is a partial result, with no
independent review or refereeing. A later [Lean formalization](FORMALIZATION.md)
covers the almost-all routing theorem.

## Source comparison

* The [1989 paper record](https://experts.mcmaster.ca/scholarly-works/135591),
  [Baudon, Fertin and Havel, pp. 44–45](https://dept-info.labri.fr/~baudon/Articles/PermutationsHn-versionDAM.pdf#page=2)
  and [West's statement](https://dwest.web.illinois.edu/regs/szymanski.html)
  concern permutation routing in a symmetric directed cube. Our bound
  leaves the all-requests question open. The stronger demand for
  shortest paths fails. The four-dimensional unrestricted case and
  obstructions to allowing two requests per source are separate results
  of Baudon, Fertin and Havel.
* [Gu and Tamaki, 1997](https://doi.org/10.1006/jpdc.1997.1358)
  partition an arbitrary permutation into two separately routable
  equal parts. Choosing a part uniformly gives service probability
  one half per request. Our theorem raises that probability to
  $`1-o(1)`$ and does not control the simultaneous routability of the
  residual set. In particular we do not improve the integer number
  of wavelengths for the full permutation.
* [Valiant and Brebner, 1981](https://www.cs.princeton.edu/courses/archive/fall09/cos521/Handouts/universalschemes.pdf)
  supplied the two-phase random-intermediate idea. Time-separated uses
  of an arc do not suffice in the circuit-switching question. Here
  randomized coordinate orders on both legs, together with a packing
  process, give a set of paths sharing no arc at any time.
* [Boppana and Raghavendra](https://www.cs.utsa.edu/faculty/boppana/papers/Dmcc90.pdf)
  treat linear-complement permutations. The present proof assumes no
  algebraic structure. It also does not contradict [lower bounds for
  shortest routing](https://www.cs.upc.edu/~dgarcia/pubs/monotonicity-testing-and-shortest-path-routing-on-the-cube--random.pdf#page=4).

## Delicate points of the proof

1. Intersection is tested on **directed** arcs. If both legs repeat
   the same arc it counts once in the set, and erasing closed portions
   of the walk cannot introduce an arc. Adding the request token is
   essential for summing the selection probabilities at the end.
2. Conditioning on using an arc may bias the other leg's endpoints
   arbitrarily. The order of that other leg is still uniform once
   endpoints are fixed. For the anchored leg we drop truncation of
   the opposite leg when taking an upper bound on a nonnegative
   marginal. The resulting dominating measure need not describe the
   joint law of the two legs. Hölder only uses marginal bounds.
3. In the visit estimate there are four pieces, eight residue classes
   per piece, one token and possibly one anchored arc. The exponent
   uses all 34 contributions. An eight-step exposure specifies the
   endpoint by a set of eight distinct flips, even when reversed.
4. The suppressed process uses the original rates in the deterministic
   flow. Deleting the suppressed rates from that flow would invalidate
   (5). The original and suppressed histories have identical state
   trajectories up to removal of the protected route whenever their
   realized event lists agree.
5. The small additive allowance for every pair cannot be summed over
   all exponentially many resources. In (7) the significant pairs are
   controlled by visits to a polynomial-size set. For the remaining
   pairs the proof uses the size bound on a **single** route and the
   actual row sum of current loads.
6. For a tuple the instantaneous destruction rate counts a hit once,
   even when several entries coincide. Counting pairs dominates the
   overcount. Index zero in that calculation pays for every suppressed
   event. The product integral bound uses initial measures, before
   any conditioning on a second resource. No positive lower bound on
   individual nonzero pair loads is assumed.
7. The union bound is over at most $`2n^2`$ pairs in one fixed route.
   Applying it to all pairs in the cube would be insufficient. The
   change of law is what makes this smaller union bound useful for
   every route under one common output distribution.

## Reproducible checks

[The checker](verify.py) enumerates both shortest legs with exact rational
masses, including routes subsequently removed by length truncation. It
tests all 24 permutations of the square and three permutations of the
three-cube, giving 403 retained labelled routes in total. It checks
the untruncated one-half arc loads on each leg, the resource caps after
taking unions, total event rates with dummies, and the single-resource
compensation identity. It also checks the overlap inequality for all
hit counts through 32 and the numerical exponents. These are finite
consistency checks. The [proof](PROOF.md) supplies the asymptotic and
stochastic arguments.

## Bounded priority search

The search used Szymanski and Szymański, Gu and Tamaki, arc-disjoint
permutations, circuit switching, bidirected hypercubes, rearrangeability,
partial permutations, wavelength routing and approximations. It covered
both catalogue branches, past and present issues and PRs, the original
records above, citations of Gu–Tamaki and Baudon–Fertin–Havel, arXiv,
DataCite including Valency, Palomar, Hexagon, aiXiv, MathDiscoveries,
the OpenAI index and public web results. [Carnes's 2005 thesis
abstract](https://scholarship.claremont.edu/hmc_theses/168/) mentions
approximation algorithms without specifying the factor. The PDF and
supplements refused access, so this comparison is incomplete.

Further checks included the Omega Institute tracker, Principia Math,
Lee Marshall's results and releases, Formal Conjectures, Mathlib,
personal repositories, the Justin Sun Prize submissions, graph theory
collections, public open problem catalogues and Erdős problem resources.
[Left to Solve](https://lefttosolve.com/p/wp-szymanski-s-conjecture)
and [the Formal Conjectures submission](https://github.com/google-deepmind/formal-conjectures/pull/9450)
were checked as possible leads. Some checks used titles, file trees,
indexed terms or metadata. The recursive Omega tree was incomplete,
OpenAlex and some GitHub searches hit rate limits, and some web endpoints
refused access. No earlier uniform near-one service bound was located.
This is not a proof of priority.
