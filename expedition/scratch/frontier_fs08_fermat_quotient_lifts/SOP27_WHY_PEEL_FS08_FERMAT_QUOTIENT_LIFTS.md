# FS-08 · Fermat quotient lifts and the common denominator

BEDROCK_MARKER: YES

Scope is exact integer and rational arithmetic. N1 records a local deduction without any claim of priority.

## Results and evidence

* N0. The prefix identity and the finite 49/75,791 census, including the absence of a third factor at all 36 first hits beyond 29 through 1000, are the input benchmark. See math0#145. The old comparison only needs a first derivative for $s<p$.
* N1 PROVED. [Theorems 1–3](THEOREMS.md) give the complete three digits, common reduced denominator, polynomial lift classification even over empty support, a single jump outside Wieferich primes for $s\ge p$ and a bounded piecewise formula for the first stable height in all cases. The prefix corollary specifies the extra height-one and height-two terms. Equations (3) and (4) together decide both orders for every step. Equations (6) and (7) concern exact valuation, with zero treated as infinite.
* N1 PROVED, finite. The prefix census through 5000 has 2,119 first hits in 1,546,798 pairs, including a transient third factor at 3967. Through 1000 all steps give 23,274 first classes. The counts of order at least three and four, each modulo its own period, are (252027,62515), (251440,23415), (251440,633) at heights 1, 2, and each height from 3. At $p=13$ the infinite progression $424+28561z$ at height one is a fourth-order family. It refutes necessity of either exceptional-prime condition.
* OBSTRUCTED. Passing a growing valuation bound from a depth filter to the height sequence fails at 5. The Morita cancellation at 3109 leaves the specific nonzero digit 125. OPEN. A density in primes, further stable prefix fourth lifts and the all-step tally at Wieferich primes remain outside this census.

## SOP-27 recursive descent

**L0.** At 3967 the height-one value is $493p^3\bmod p^4$, yet the stable second digit is 1409. At 13 the pair (2,3) of support parameters reaches order four only after moving to a later representative. Neither phenomenon appears in the original prefix table.

**L1.** Cancellation at 3967 uses $1409+2558=p$, the opposite effect to heights one and two at 17. At 13 the second-digit polynomial $70+82z+26z^2$ vanishes modulo 169 at $z=2$. At 3109 the uniform first lift leaves an independent second polynomial.

**L2.** Constant, linear and quadratic coefficients respond to distinct step digits. Shifting by $p^{h+1}$ translates only the high quotient of each rising binomial. The test at the next free digit is affine even when the preceding polynomial is quadratic. The singular branch gives zero, one, two or all roots of the reduced quadratic before the last digit is free.

**L3.** For fixed $s$ the height threshold uses $t=\max v_p(b_j)$ over positive indices, with default zero. Above $t$ a changing term has order at least $h-t$ after division by $p$. Below it the support is shared. In the middle all coefficients stabilise to the exact precision needed for (7), so the last height alone records any discrepancy there. This explains why first stable valuation is distinct from the first time the limiting order appears.

**L4.** For the simultaneous-support phenomenon, the numerator $u_kj-u_jk$ is bounded in absolute value by a strict $p^2$ and divisible by $p^{h+1}$. For the product formula, multiples of $X$ give $n+1$ exactly. All remaining near-unit factors contribute through their first two elementary symmetric sums. The endpoint subtraction shares its rising binomial before any division. Carry propagation through $n+1$ and the exceptional factor at three cannot be omitted.

**L5.** Integer division with remainder, the zero multiple inside a strict interval, the factorial recursion and the inverse pairing $i,p-i$ are the bedrock. A second derivation by cubic factorial interpolation checks the same large residues. No probabilistic distribution or analytic continuation supplies a missing digit. For the failed transfers the terminal fact is that shift fixes a nonzero constant whose coefficient survives reduction.

## LPI-95 neighbouring calculations and second-order emergence

**U-1 · Resonance.** The verifier sweeps complete first supports at the arithmetic periods, including the boundary $s=p$, the full strip up to $p^2-1$ through 1000, and much larger examples such as $5^{80}+1$. At 347 and seven the successive orders pass through at least four, exactly three, then one. Equations (5)–(7) explain the crossover.

**U-2 · Additive and multiplicative forms.** Replace $p$ by a formal variable $x$ in $P_{j-1}P_{sj}$. The log starts $-xl-x^2J/2$ and the product starts $1-xl+x^2(l^2-J)/2$. This separates the primitive harmonic term from the quadratic cross term. The computational comparison uses $E_{j-1}+H_{j-1}H_{sj}+E_{sj}$ and the unsplit endpoint. Division by two is a unit. A factorial loss at degree $p$ is not an explanation for the second digit.

**U-3 · Factor modes.** Separate low, high and endpoint contributions before comparing signs. The linear shift alone fails at (13,424) by 104 modulo 169 in the normalised quotient. Restoring the quadratic gives zero. At five deleting the endpoint changes 375 to 125 modulo 625. At 17 deleting the second-height term falsely gives a fourth factor.

**U-4 · Isolated discrepancies.** The anomalous sign at 3967 rules out a universal minimum law from above 29. The vanishing slope at 7 rules it out independently. A common denominator emerges from the attempted widening to non-prefix steps. Applying the same cross multiplication to *all* interior indices synchronises the positive carry valuations and proves (6) and the middle-interval reduction in (7). Thus the secondary discovery is peeled down to the same strict integer bound at L5.

**U-5 · Opposite directions and Law 5.** The universal claim that large steps need a Wieferich or Wolstenholme prime fails at 13. Conversely the Wieferich boundary cases 1093 and 3511 stay at order two. Changes in the formal next quotient digit translate the missing images by a unit, with no inference about their distribution in primes.

* EXACT_ISOMORPHISM applies to the unit-product identity in the Morita recursion and to the raw first difference after $m=p^h-1,n=1$. At step 3 and 3109 the bucket is zero and interpolation gives $2256m^2+2131m$, value 125 at $-1$.
* STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION applies to the Faulhaber and Q21 lag products acting across depth versus height. The Legendre factorial count is shared exactly. Both lag products applied in height preserve $15\bmod25$ for $(5,3)$. The matching local Faulhaber source is `u_e6_p11_faulhaber_walls/FINDINGS.md` and the relevant public project is math0#119. The supplied number #137 resolves to a different subject. The local Q21 source was consulted read-only.
* REJECTED_VOCAB_SMUGGLING applies to deducing any prime density or an unfiltered cubic tower from the common language of carries.

## Reproduction boundary

The proof and endpoint audit are in [THEOREMS.md](THEOREMS.md), with five additional comparisons in [WHY_PEEL_ANALYSIS.md](WHY_PEEL_ANALYSIS.md). The self-contained verifier imports no previous study. It uses ordinary binomials, an independent factorial table, cubic block reconstruction and 15 killed alterations. The batch supplied suggestions only. Four responses included text and one exhausted its output allowance without an answer. In particular the suggested valuation one at $j=p$ is false, and the complete-block proof above avoids it. No batch output is a proof dependency.

The [follow-ups](FUTURE_BACK_UNLOCKS.md) retain the remaining open questions. All secondary results in this document are included in the descent.

<!-- SOP27-BEDROCK: STOP -->
