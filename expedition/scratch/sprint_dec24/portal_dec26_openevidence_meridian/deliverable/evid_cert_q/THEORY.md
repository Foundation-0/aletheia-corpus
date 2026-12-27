# Inverting mean evidence under arbitrary dependence

Let each null p-value satisfy P(p ≤ u) ≤ u on [0,1]. Dependence is unrestricted. For 0 < p ≤ 1 define

> E(p) = ∫₀¹ a p^(a−1) da = (1−p+p log p)/(p log² p), with E(1) = 1/2.
>
> G(u) = ∫₀ᵘ E(p) dp = (1−u)/(−log u), with G(0) = 0 and G(1) = 1.

Integrating over p first gives G. The integrand makes E strictly decreasing and strictly convex. Each E(p) has null expectation at most one. Inverting the average at level α rejects when Σ E(pⱼ) ≥ mT, where T = E(α). This is a separate tail question.

## 1. Sharp probabilities

The table gives attained maxima. The two-look column is exact. The other intervals round outwards. The last column gives explicit finite lower witnesses in the same order. Each finite column permutes the ranks 1 through K and leaves the remaining ranks fixed. Divide by n to obtain super-uniform marginals.

| α | m = 2 | m = 3 | m = 4 | K for m = 2, 3, 4 over n |
|---|---|---|---|---|
| .05 | .1 | [.13468235613417, .13468235613418] | [.15370020219113, .15370020219114] | 3999, 5384, 6145 over 40000 |
| .01 | .02 | [.02703827501512, .02703827501513] | [.03101631617647, .03101631617648] | 3999, 5405, 6200 over 200000 |
| .001 | .002 | [.00271408979042, .00271408979043] | [.00312980811541, .00312980811542] | 3999, 5425, 6256 over 2000000 |

**Two looks.** Rejection requires min pⱼ ≤ α. For α ≤ 1/2 reflect a uniform U about α on [0,2α] and leave it unchanged elsewhere. Convexity forces rejection on that block. This attains 2α. On the grid i/n with integer a = nα, reflect ranks 1 through 2a−1 about a. Outside {i ≤ a−1} ∪ {j ≤ a}, the evidence sum is at most E(a/n)+E((a+1)/n) < 2T. The grid optimum is therefore (2a−1)/n, including 9/100 at .05.

**Upper certificate.** Fix 0 < c < d < 1 with r = E(d) < T. Put φ(x) = min(1, max(0,x−r)/(m(T−r))). On rejection, Σφ(E(pⱼ)) ≥ 1. A saturated term suffices, and otherwise dropping negative contributions only increases the sum.

Super-uniformity bounds the expectation of the decreasing function φ∘E by its integral under uniform input. Bound the integral on [0,c] by c, use the unclipped positive part on [c,d] and zero elsewhere. Thus

> P(reject) ≤ m [c + (G(d)−G(c)−r(d−c))/(m(T−r))].

**Exact characterization for the six remaining cells.** Define c,d by the following two equations inside the corresponding rational boxes in `results/sharp_inflation.json` under `sharp_continuum`.

> E(c) + (m−1)E(d) = mT
>
> G(d) − G(c) = (d−c)T

Then **b = d + (m−1)c** is the sharp probability. Substitution in the upper certificate gives b. The proof of attainment uses [Wang and Wang, Theorem 2.4 and Corollary 2.9](https://sas.uwaterloo.ca/~wang/papers/2011Wang-Wang-JMVA.pdf). Their complete mixability theorem is the external mathematical input.

The program checks the numerical hypotheses. The theorem itself is used as a lemma.

**Central block.** With probability d−c, each p has conditional law Uniform[c,d]. The corresponding evidence has decreasing density on [r,E(c)] because its density is proportional to 1/|E′(p)| at p = E⁻¹(x), and |E′| decreases with p. Its mean T equals r + (E(c)−r)/m.

The theorem supplies a joint law of these m evidence variables whose sum is identically mT. Transform each back to p.

**Tail block.** With probability mc choose a uniformly random coordinate for U uniform on [0,c]. Give all others V = d + (m−1)(c−U).

The sum E(U)+(m−1)E(V) is convex in U. Its derivative at c is E′(c)−(m−1)²E′(d) < 0 by the checked secant bound below. Its minimum on this interval is therefore mT.

**Remainder.** With probability 1−b set all coordinates to a common uniform draw on [b,1]. There is no rejection there.

Each coordinate now has density one on each of [0,c], [c,d], [d,b] and [b,1]. Endpoints have zero mass. The first two pieces together have probability b.

**Why the boxes suffice.** For d > α the first equation defines a unique continuous decreasing c(d) in (0,α). The verifier brackets c by 80 steps of rational bisection at each tested d.

It requires opposite signs of G(d)−G(c(d))−(d−c(d))T at the two outer endpoints and preserves them through 42 bisections. Continuity supplies a root. Let B bound c from above and L bound d from below on the final interval. A positive rational step h gives

> |E′(c)| ≥ (E(B)−E(B+h))/h > (m−1)² (E(L−h)−E(L))/h ≥ (m−1)² |E′(d)|.

Convexity gives the weak inequalities. The verifier certifies the strict one, and 0 < b < 1. These tests suffice even without global uniqueness. The search seeds have no authority over the answer.

**Numerical independence.** The witness verifier takes twelve outward-rounded square roots of p on a 320-bit grid. For z = 1−p^(1/4096), it checks z < 1/16 and sums the first 64 terms of −log(1−z) by interval arithmetic. After rescaling the remaining tail is at most 4096 z⁶⁵/(65(1−z)) < 2⁻²⁴⁷.

All comparisons use rational endpoints. The binder separately uses an atanh series. The certificate checker brackets the logarithm by exponentiation and sums a positive series for E.

## 2. Dependence and correlation

On 100 worlds, reverse only ranks 1 through 8. Each reversed pair averages .045 before calibration. Jensen's inequality gives inverse mean evidence ≤ .045. The rejection rate at .05 is 8/100 and correlation is exactly 27747/27775. Reversing nine ranks instead reaches the grid optimum above.

For two continuous uniform looks with correlation ρ, write h = P(reject)−α. Each crossing event p₁ > α ≥ p₂ or p₂ > α ≥ p₁ has probability q ≥ h. On the first, each of p₁−α and α−p₂ integrates to at least q²/2 over the event because each marginal density is one.

Cauchy-Schwarz gives an integral of (p₁−p₂)² at least q³ there. Both crossings give 1−ρ = 6 E[(p₁−p₂)²] ≥ 12q³.

Reflect [α−h,α+h] and leave the rest fixed for 0 < h ≤ min(α,1−α). This achieves excess h with 1−ρ = 16h³. Positive excess persists arbitrarily near one, but it vanishes in the limit at fixed α.

For m = 3,4 one may mix the attaining law with identical uniforms. Any positive mixing probability gives inflation and all pair correlations tend to one as that probability tends to zero. At shrinking α the whole attaining block has length ≤ mα, so even the maximizing couplings have pair correlations tending to one.

Conditional independence also leaves room for inflation. In the two-look reflection construction, condition on the unordered pair and draw each look independently by a fair coin. At least half the looks choosing the smaller p suffices. The limiting rates are 3α/2 for two looks and at least 11α/8 for four. These are examples, with no optimality claim for this class.

For arbitrary m and rejection mass b, the integral of each E(pⱼ) over that event is at most G(b) by decreasing rearrangement. Thus G(b)/b ≥ T. The verifier obtains upper bounds .345223, .0826745 and .0104309 in table order.

For any b with strict inequality, draw conditionally independent uniforms on [0,b] with probability b and otherwise on [b,1]. The law of large numbers gives rejection probability approaching b. This explains the supremum over m. At b = Cα with fixed C, G(b)/(b E(α)) grows like |log α|/C, so the factor over all m is unbounded as α decreases.

## 3. Valid alternatives

For fixed nonnegative weights summing to one, the weighted mean e has expectation at most one. Markov gives P(e ≥ 1/α) ≤ α, hence min(1,1/e) is valid, with value one at zero. At .05 the dual certificate with T = 20 gives upper bounds .002112, .002865 and .003304 for m = 2,3,4. These are upper bounds for this particular calibration.

For a test at .05, replacing the raw inverse threshold by .025, .0185167 or .0161595 respectively also suffices. At .01 use .005, .00369165 or .0032082. At two looks Bonferroni contains the corrected rejection region. At three and four the test Σφ ≥ 1 contains it at the same level. The file records rational points (p,1,…,1) that separate the regions. This proves strict domination of the tested fixed-level rules.

The scale-free witnesses put pⱼ = iⱼ/n, with raw mean threshold t = a/n and n ≥ K.

A block of K rejecting rows forces a valid multiplier of at least K/a by choosing n sufficiently large.

Upper certificates integrate the same clipped linear function on x = p/t over [0,∞), using 1/x or −log x as the score and threshold 1 or 0 respectively. For arithmetic means, Σ(2−pⱼ/t)₊/m ≥ 1 on rejection, with expectation ≤ 2t. At m = 2 twice the minimum bounds all three scaled means from below.

| Mean | m = 3 multiplier bracket | m = 4 multiplier bracket |
|---|---|---|
| Harmonic | [2.743, 2.745644] | [3.216, 3.218742] |
| Geometric | [2.521, 2.524304] | [2.655, 2.658217] |
| Arithmetic | [1.997, 2] | [1.998, 2] |

At m = 4 and .05, twice the arithmetic mean rejects equal p up to .025 and never rejects a single signal with the other three at one. Bonferroni reaches .0125 in either case. The full grid comparisons in the JSON use the computed upper multipliers. A validity bound alone does not settle admissibility among all merging rules.

## 4. e-BH

Keep all M registered hypotheses. Choose the largest k with kαe₍ₖ₎ ≥ M in decreasing order, or zero if none qualifies. Each false rejection has 1 ≤ αk eᵢ/M. Dividing by k when positive gives FDP ≤ (α/M) Σ eᵢ over true nulls. Taking expectations gives FDR ≤ α M₀/M under arbitrary dependence. Rounding an e-value down or replacing it by zero on abstention preserves the inequality.

The verifier checks this pointwise on 300 finite examples and one attaining α, with 20 nulls all taking value 20 on one of 20 worlds and zero elsewhere. Separately, among 15,150 exact boundary comparisons, binary64 misses 480 with `M/e/k <= alpha` and 433 with `k*alpha*e >= M`. These diagnostics have no vote in the exact decision.
