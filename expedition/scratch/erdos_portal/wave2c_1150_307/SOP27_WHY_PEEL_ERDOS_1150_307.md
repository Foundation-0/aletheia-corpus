# SOP-27 · Why-peel for Erdős 1150 and 307

18 December 2026. [Foundation-0/math0 PR 169](https://github.com/Foundation-0/math0/pull/169) contains the mathematical arguments and both implementations. The accompanying `ERDOS_1150_307_CERT.json` gives hashes, exact statements, numerical certificates and replay metadata. The checked-out source snapshot here is [erdos_1150_307](erdos_1150_307/README.md).

## Law 4 · Status before attribution

The exact decoded displays from [1150](https://www.erdosproblems.com/1150) and [307](https://www.erdosproblems.com/307) are in [1150.statement.txt](evidence/1150.statement.txt) and [307.statement.txt](evidence/307.statement.txt). Direct HTTPS succeeded for both pages and both discussion threads. Each showed zero formal proof claims in its forum counter. The [1150 thread](https://www.erdosproblems.com/forum/thread/1150) contains an objection to the final concentration argument in [el Abdalaoui, 2025](https://arxiv.org/abs/2504.21499). More recent formal evidence matters here.

* **1150.** The [tracker](https://github.com/teorth/erdosproblems/blob/18cb92a53c57916bdff8621190fd6ef642ac58e7/data/problems.yaml) has separate informal and formal fields. Its January informal label is open, its November formal field points to [the September 2026 proof](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/Littlewood/Main.lean#L187), and the combined label is open (Lean). The result makes the proposed fixed gap false. The shift from degree $n$ to length $N=n+1$ disappears in the limit. [The October theorem](https://github.com/openai/math/tree/main/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026) gives both sides. The two-sided version is a separate input and receives no claim of local formal verification. The single-polynomial negation, unbounded merit and ordinary ultraflatness are prior art.
* **307.** The [discussion](https://www.erdosproblems.com/forum/thread/307) records why a nonzero summand modulo a prime does not preclude a zero sum. The tracker says verifiable. No accepted solution was located. The [current Bonfioli manuscript](https://github.com/ElVec1o/erdos307/blob/a46fe87854a8b3028597ba3ff012303edb48362b/paper/erdos307.tex) cites Ufnarovski and Åhlander (2003) on the two-cycle, Qiao, Wang and Bado on refinements. Its December 17 version reports the general computer-assisted bound 61, with a named hypothesis in the formal replay. The mass argument alone gives 59. We use only this last elementary threshold. The comparison here is to its 211 and 66 for **specific splits**. The general bound concerns all splits. We obtained 213 and 70. No prime witness, complete obstruction, exact attainable minimum or absolute priority is claimed.
* The [0thernes work](https://github.com/0thernes/barker-hadamard-frontier) and merged [math0 #102](https://github.com/Foundation-0/math0/pull/102) concern Barker or **circulant** obstructions. Order 16 is excluded there for a real circulant Hadamard, whereas general order-16 matrices exist. The combined collaborator sweep, the live [1337isnot1337 repository](https://github.com/1337isnot1337/solved-conjectures), targeted PR/title queries and searches on low PMEPR, Hadamard merits and derivative cycles produced no matching theorem for the two finite enumerations or the new splits. This is a bounded search. [Davis and Jedwab](https://doi.org/10.1109/18.796380) already supply the path construction. Our finite proof checks what every optimiser must satisfy.

## Operator audit and provenance

The matrix, PR index, collaborator sweep and probes directory were checked. Probe 5C imports its operative matrix from the codec. Its unused literal is different. The first 16 sign rows in each of the five live Sloane files agree with our generators, and Had.16.3 matches the codec exactly. There is **no standalone 307 derivative probe** among the five scripts and five outputs in that directory. The matrix entry and live literature supplied the reduction. The new code independently checks the cycle conditions.

The relevant live PR views are stored under `evidence/pr*.json`. [siliquant 190](https://github.com/Moissanite-Labs/siliquant/pull/190) motivates peak relative to RMS, [191](https://github.com/Moissanite-Labs/siliquant/pull/191) gives an unnormalised transform convention, [195](https://github.com/Moissanite-Labs/siliquant/pull/195) distinguishes block and full mixing, and [178](https://github.com/Moissanite-Labs/siliquant/pull/178) distinguishes a matrix and its transpose. Exact SphereMap-name search returned no PR. [157](https://github.com/Moissanite-Labs/siliquant/pull/157) is a spherical codebook study and [159](https://github.com/Moissanite-Labs/siliquant/pull/159) a spectral comparison. Neither proves a circle norm estimate for sign polynomials. No serving metrics or numerical weights entered the calculation.

## L0 · What was reproduced?

Best supplied rows have energy 120 and 248 and merit ratio $31/15$. The independent length-16 random expectation is exactly 120. Under shared signing and ordering the sharp worst energies are 56 and 40 in that order. At fixed length 16 the four continuous peak minimisers belong to the two classes with quartic optimum 40. The source comparison alone cannot imply that result. At the four larger orders we distinguish pairs only.

For 307 the exact sums are $B/A$ and $A/B$ for products $A,B$. Replacing them by $1/B$ and $1/A$ loses the numerators. The first 59 prime reciprocals already exceed two. The unit relaxation and one-direction derivative test have false positives.

## L1 · Why does a common operation matter?

One row can absorb arbitrary column signs. After taking overall signs out of columns the invariant for several rows is the multiset of antipodal patterns. At order 16 it is efficient to exploit affine blocks, paired differences and the row Gram matrix. In the asymptotic transfer, Walsh inversion makes the same pattern counts accessible through even moments. The same permutation corrects all selected rows only because the class counts match exactly after the repair.

For primes, reduction modulo each factor makes the numerator coprime to the product for that same set. Both reciprocal fractions must therefore be exact inverses in lowest terms. This is stronger than a total-mass inequality.

## L2 · What fails under a simpler comparison?

Sampling the circle gives a lower bound on a peak. The two continuous verifiers close the intervening intervals independently by Bernstein control values and a derivative bound. The sharp peak is represented by an explicit Chebyshev polynomial, with a rational enclosure and all four matrices. The discrete character-grid calculation at other orders cannot substitute for it.

For a split $A=dg$, fixing $d$ gives $B=d'g+d$, so all primes dividing $dd'$ are unavailable and $s(B)=d/d'-d^2/(d'B)$. Omitting a known small prime from a fixed comparison sum can severely inflate the approximation denominator. Deleting it from the reference first removes that cost for every descendant of the branch.

## L3 · What actually eliminates the large cases?

For three primes the Euclidean algorithm measures the nearest nonzero linear form at the current denominator limit. With the partial reference $R$ of product $D$, the modulus is $5D$. The final permissible integer error is only $36f^2$ where $f$ is the remaining omitted product. The independent verifier inverts the numerator modulo $5D$ for the final comparison. It checks exact masses where the primary calculation uses downward integer rounding with explicit slack.

For four primes only twelve $r$ survive in $d=6r$. The 62-term interval test caps the penultimate factor for the difficult 64-term cases. The last factor has no assumed height cap. Continued-fraction separation on either side of inserting that factor contradicts the available reference product. The independent program enumerates complete omissions instead of pruning on partial references.

## L4 · What lifts and what stays finite?

The two Golay towers are explicit and retain positive quartic excess. The simultaneous ultraflat transfer uses a different ingredient, a short flat seed with a random padded tail. The tail absorbs cyclic wrap. Pair correlations control all even moments in expectation. Random deletion and independent signs restore the exact pattern counts with a small uniform Fourier cost. A diagonal tensor argument gives super-polylogarithmically many rows for fixed matrix powers. This yields no claim for all rows or any fixed polynomial proportion.

For cycles, both square conditions at $AB$ lead to congruences modulo squared opposing divisors. The analytic count uses smooth-number estimates and complete inverse sums. It bounds a population without ruling out individual survivors. Finite controls cover the decomposition through 10000. They do not verify the asymptotic proof.

## L5 · Irreducible tests and remaining uncertainty

The Gram condition and the use of one signed column permutation distinguish genuine simultaneous claims from independently chosen words. A smaller peak would give another 16-clique among the 148 surviving words, without any active row. Both enumerations exclude it. The four-prime and three-prime arguments would fail on a feasible fully specified omission set whose denominator test cannot separate the actual target. The programs raise an error at such a leaf. Neither test decides the unrestricted prime equation. Hall's order-16 classification and the cited flat seeds are external inputs. The research notes have not undergone formal proof replay or peer review here.

## LPI-95 · Neighbour excavation

| Item | Transfer | Second step and falsifier |
|---|---|---|
| U-1 · Wider simultaneous families | Replace absolute Walsh moment sums with a tighter pattern count estimate. | A missing target class with positive requested multiplicity tests any proposed sparse repair. |
| U-2 · Other Hadamard orders | Use quadruple incidences when product histograms coincide. | Prove a complete structural cover before reporting an orbit optimum. One missed class defeats completeness. |
| U-3 · Larger prime splits | Move the reference as omitted factors become forced. | A feasible leaf with zero Euclidean gap needs further branching, never automatic rejection. |
| U-4 · Two-member side | Apply the inverse final test to Wang’s large comparison product. | Failure to cover any admissible omission family prevents a stronger cardinality claim. The reported 1418 total was not improved here. |
| U-5 · Both squares | Track the rational shifts in the square factorisation. | Nonzero shifts or a nontrivial square multiplier distinguish square hits from a prime two-cycle. |

## Replay and delivery

The CLI rejected a literal `--thinking` flag. The supported configuration `-m gpt-6.3-astra -c 'model_reasoning_effort="ultra"'` reported the requested model and effort during independent review. The research workers were explicitly assigned that model and effort. The local log and critique are retained. The apros skill and its register samples were read for external writing.

All five independently written pairs compare complete JSON outputs byte for byte. All 16 targeted code mutations were detected in three isolated runs, with one common SHA-256 `b9324f7379ea1319da98312cf959fcd69319f3c2d30890739e8d51a58e864e30`. The PR head was checked against the live author, commit, base, changed paths and requested scope. The final preflight covered 30 open PRs. The commit included `[skip ci]` because the repository runs a full Lean rebuild for ordinary pull requests. The local tests used no Lean build, model weights, accelerator or bytecode cache, and no third-party pull request was made.
