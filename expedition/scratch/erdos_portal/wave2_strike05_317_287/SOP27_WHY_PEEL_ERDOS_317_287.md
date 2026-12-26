# SOP-27 · Erdős 317, part 2 and 287

Local record for STRIKE-05, 18 December 2026 UTC. Both results are partial. The associated JSON contains the input hashes, statement snapshots, exact finite witnesses, replay counts and scope.

## Statement check

I checked the actual text on [317](https://www.erdosproblems.com/317) and [287](https://www.erdosproblems.com/287), both forum threads and the [community data](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml). The HTML pages show zero proof claims, with 8 and 22 comments respectively. The data gives “open” for 317 and “falsifiable” for 287. That second label means a finite counterexample would settle it. The site counts are not a literature review. The archived text in 317.html.text and 287.html.text preserves the quantifiers and the full displays. The mission spec calls its field a summary, and it omits the explicit k ≥ 2 on 287.

The first question on 317 asks for an exponential upper bound. The work here concerns only the second. One equality after 4 would disprove our stronger threshold but would leave the eventual claim open. On 287 the denominators are distinct integers greater than one, increasing, with sum of reciprocals one. A single support with all gaps one or two would settle it negatively. The support {2,3,6} gives equality at the proposed gap three.

## Why-peel

### L0 · What persisted?

The signed upper-half test excludes 1,996 of 1,996 cutoffs from 5 to 2,000. The conservative depth-two consecutive-pair test excludes 19,995 of 19,995 maxima from 6 to 20,000. Depth one on the same range leaves 11,369. I rebuilt the interval coverage using an elementary suffix. Depth-one prime powers are all above half the endpoint, so switching the conservative suffix to the half interval preserves that null. The direct tests and the controls survive optimisation. The much larger ranges in the certificate use event intervals and explicit prime pairs.

### L1 · Why these two questions share a calculation

The relevant object is the valuation of a rational sum at one prime. For 317 the target has the most negative possible valuation at every prime in the least common multiple. For 287 the target is integral at every prime. A term below the top valuation disappears in the first residue calculation. A unique peak therefore forces a signed coefficient in one problem and excludes a positive denominator in the other. Cancellation at a tie has to be checked on the units.

### L2 · Why the crude congruences do not settle the quantifiers

For 317 the top surviving terms at p are indexed by qj, q the maximal p-power, j ≤ floor(n/q) < p. Only at depth one is the test just a choice of sign. The sign of the target can be fixed globally by negation. This leaves independent signs at distinct singleton primes. Squaring loses sign information but preserves necessity. An upper-half prime exists by classical prime interval theorems, but knowing its location gives no value for the missing unit L/q. No prime spacing result used here forces that unit outside ±1.

For 287, declaring all multiples forbidden because there is a largest *available* exponent would miss the case where its entire layer is absent. Use the highest *selected* exponent instead. At depth two the cleared weights are 2 and 1, so clearing reports {2,3}. The actual reduced numerators give {3}. The odd cofactor 1 is the only one contributing at two. At three the pair can cancel. Thus the crude test loses information in a known direction.

### L3 · Why lower digits have different costs

For 317, the largest-prime factor labels a top group uniquely. It also labels all the repair groups below it. To repair one odd digit take the larger of j and p−j and adjust the sign, then shift the cofactor by a power of two chosen before solving for j. Every repair denominator exceeds n/4. This leaves all nonbinary terms up to floor(sqrt n) free for balancing. The powers of two that remain then settle the exact residual in the real interval (−2,2). The signed construction needs no asymptotic completion theorem. The smooth auxiliary construction also makes all tests with floor(n/q) ≥ (1+ceil(log₂p))² automatic via the factorial lower bound on the lcm.

For 287, forcing a term at one prime can change the feasible residues at another prime. With one prime fixed, undecided units can always be included and the remaining multiples are isolated. A run of lower valuations with p−1 free terms per valuation can absorb every carry. Only the higher levels need a subset-sum calculation. The modulus after cutting that run has an explicit bound in terms of p and the number of assignments. The interval [9,18] with 9,15,18 selected illustrates the risk at three. The two multiples of nine pass their first digit, but the forced 15 obstructs the next one.

### L4 · Why comparisons and intervals help

Writing L=AB for the large-prime product B and F=lcm(1,…,K−1), a unit numerator gives F u B + v A = F. The size condition for a centred v is explicitly F H_{K−1} Σ_{p|B}1/p < 1/2. In particular, no unjustified asymptotic estimate uniform in K is needed. There is still a residue to represent. At K=2 the two factors have the same first-order logarithmic size. A general exponential domination assertion at that boundary would be unjustified.

Two scaled minima at one cutoff give a divisible product x y (y²−x²). Five distinct values give ∏ x_i ∏(x_j²−x_i²). Repeated sign classes force valuation at least seven above half the cutoff and two on the next prime band. These multiplicities control the accumulated errors when summing lengths over distinct rational records. The proof yields the upper-density function in DENSITY.md. It controls how much of the line can be exceptional without ruling out a single remote point.

At depth two on 287, consecutive forced omissions turn each certified pair into a full interval. At depth five, 2q^e and 2q^e+1 do the same with a larger ratio, since the harmonic mass above 2q^e is below one until at least floor(27q^e/5). The order of 2 proves the large partner prime using q alone. The list is independently generated and replayed from b=2. There is no invocation of a Sophie Germain distribution law or extrapolation of the observed ratios.

### L5 · Bedrock and exact outstanding predicates

What makes a digit repair possible is invertibility of the surviving cofactors, plus either a complete set of signed representatives or growth of a nonempty proper subset of a prime field under translation. A nonzero translation has one orbit. Every repair preserves earlier digits by divisibility. The only real estimates needed to turn these statements into finite certificates are the binary range and harmonic mass bounds. No additional recurrence follows from these facts.

* 317. At each remaining n, the target is attainable exactly when every nonautomatic prime test in (1) of SIGNED.md accepts 1. This is sufficient even at finite n. A single failed coordinate is a minimal exclusion witness. Every equality beyond the certified range would need all coordinates. Proving eventual failure of at least one coordinate at every cutoff remains open here.
* 287. For each b beyond the chain and each 2 ≤ a ≤ floor((b+1)/2), force endpoints, propagate gap and exact mass inequalities, and project both possible values of each undecided variable at each prime. Any contradiction excludes the interval. In a surviving interval require a single common binary support passing every prime with mass strictly between zero and two. Integrality then forces exactly one. This is an exact residual decision problem. Intersecting the individual sets of possible terms would be weaker, since their completions may differ. No uniform contradiction or counterexample was obtained.

## Operator audit

The complete mission object and the two specified probe sources were read before the attack. The organisation index identified the cross-repository references. Live PR metadata, changed files and head pins were fetched with the requested command. The local JSON records those pins.

* math0 #119 and #120 are merged. Legendre's floor count in #119 underlies the short proof that y times every binomial coefficient in row y−1 divides L_y. The covariance result in #120 supplies no prime-distribution bound.
* bi0 #6 is open. Its exact Nair identities include nair_lcm_ge_four_pow and lcmRange_half_eq_full. The signed proof uses the direct every-y binomial argument, recovering the same odd-index bound.
* bayt-al-hikma #39 is open. Its chord ratio C/(2+S) and quadratic units give no Egyptian-fraction distribution theorem. Clearing denominators is legitimate here only with the coprimality and valuation checks above.
* fractals #69 is open. The reusable point is the distinction between unique valuation and a tie of units. Its flux identities are not hypotheses of either proof.
* In the collaborator sweep O09 and O10 are attributed to 0thernes in the pinned links. O09 suggested summing costs over record intervals, with a new proof of all the necessary inequalities. O10 suggested tracking singletons and proving a size bound via lcm divisibility. The finite transversal results and intermediate-prime external certificates prove no assertion used here. No attribution of these papers to 1337isnot1337 is inferred from the combined file name.

## Independent work and priority limits

The installed CLI rejected the literal thinking flag. The explicit model and model_reasoning_effort setting ran successfully, reporting the requested model and ultra effort. Its independent analysis in model.log considered spacing and prime clusters. I have not promoted its analytic sieve claims to proved results here. The published study supplies all its own arguments except the prime number theorem.

The earlier [signed density note](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals) already gives the 6/5 separation, density one for subexponential thresholds and a billion-cutoff computation. The [reciprocal subset paper](https://isitsolved.com/journal/2612.00596/a-local-to-global-criterion-for-reciprocal-subset-sums-with) already gives the modular digit construction. Compare the explicit finite signed completion, the record density bound and the stronger distance sweep here. For 287 compare [Peng](https://hexagonmath.org/2612.00039v1) and [Chen](https://doi.org/10.5281/zenodo.25079898). Chen's effective paper already describes the prime-power device and a chain ending above 2.34·10^1025. The new range is independently certified without adopting the separate initial segment or the proposed analytic tail. No priority or completeness claim is made.

## LPI-95 · Neighbour excavation

| Item | First transfer | Second step and falsifier |
|---|---|---|
| U-1 · 311 | Reuse prime groups for distance from one to an unsigned reciprocal subset. | A signed lift can consume both signs. For each candidate enforce a nonnegative support and check the integer carry separately. A single necessary negative term invalidates that witness. |
| U-2 · 320 | The first-digit images give exact fractional-part counts. | Sum the lengths of attainable integer lifts in each fibre. A missing lift inside a purported filled interval rejects its claimed radius. |
| U-3 · 317 part 1 | The density proof bounds the frequency of unusually small scaled minima. | An upper bound at scale 2^(−n) would need actual small attainable residues on every cutoff. Density-one lower bounds cannot imply it. Compare exact minima before extrapolating. |
| U-4 · Larger denominator gaps | Replace pairs of forbidden terms by d consecutive forbidden terms when testing gaps ≤ d. | Verify every prime-power witness and common interval. The one-prime lifting proof uses isolation at distance one, so a different gap requirement must be checked again. |
| U-5 · 287 joint obstruction | Preserve several correlated residue sets through forced-neighbour propagation. | Test simultaneous completions on overlapping prime multiples. Distinct single-prime witnesses are insufficient. For a finite extension prefer an audited chain with the first and last covered integers for each link. |

## Replay record

The evidence subdirectory holds the original statements, CLI transcript, search inputs and logs. The verified public commit is [9b5eb4409508](https://github.com/Foundation-0/math0/commit/9b5eb44095085d281cb025e886f1e7b29e34d6e6). The three full output hashes agree at 125c6163ffe063dfd105f0aec65d9fb1f29ff04b7cbbb656633e9ebdf8a2fcd4. The temporary clone was removed after remote verification.
