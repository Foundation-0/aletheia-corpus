# Partial independent audit of PR 301

This is an incomplete audit. The script checks the 13 concrete certificate rows and the global floor for the stated numerical system at t = 0. It does not certify the asymptotic branch, all global optima, or the requested counterfactuals. It does not independently validate the imported Lean theorem chain.

## Layer 1: threshold arithmetic

For the t = 0 row, D = r = 2304, j = 1078, m = 512, and the least size exponent is 19. The threshold product is

`19 * 1031 * 211815584 * 4000 * 2304 * 513 = 19616883228635332608000`.

It is exactly `74832470812360125 / 72057594037927936` times `2^74`, so its ceiling binary logarithm is 75. Independent ceiling bit lengths of individual factors do not sum to 75: carries and rounding prevent a unique additive integer bit attribution. A causal allocation requires a specified order and explicit counterfactual models.

## Layer 2: capacity and fixed choices

The result is conditional on the numerical certificate system, including the prescribed form D = 16d(l+3), m = 2^l, the room inequality, and the coefficient 48(D+j)+2. These are distinct from a proof that 75 is the best possible abc constant by other methods.

## Layer 3: representation swap

A general integer m is not defined by the existing system alone: the link between m, l, D and the imported amplification theorem must be specified before an exact replacement can be assessed. No quantitative dyadic or range-constant counterfactual has been certified here.

## Layer 4: inversion and slope

The slope inequality forces D > (t+2)j. The room condition yields 63j >= 5640d+189. Since D = 16d(l+3), these imply a lower bound on l growing asymptotically at least as (235/42)t. The threshold contains two factors linear in 2^l, which gives a corresponding leading lower-bound rate 235/21, below 23/2. This does not prove that 23/2 is optimal, nor does it independently certify the claimed asymptotic upper bound.

## Layer 5: certificate and review notes

The independent script establishes the floor 75 for the numerical certificate system at t = 0, with the displayed row attaining it. The room inequality is reduced to 63 consecutive values and its nonpositive period increment. For all t = 0 tuples, slope and room force l >= 9; outside d <= 96 and b <= 256, a monotone lower bound on the threshold exceeds 2^74. Inside the box the script enumerates d and l with least feasible u and b and terminates using a monotone lower bound. This is a certificate for that system, not for unrestricted proof methods.

For @orda-aska:

1. State the scope of the global floor explicitly: it is optimal within the certificate inequalities, not necessarily among all possible proofs.
2. Give the residue-class argument and the monotone outside-box cutoff alongside the computation, so the unbounded quantifiers are independently reviewable.
3. Distinguish a verified asymptotic upper bound from an optimal slope, and specify how a non-dyadic amplification would change every dependent parameter before reporting gains.

T1: fixed parameterization identified. T2: quantitative swap remains open. T3: necessary slope bound derived, not a matching asymptotic result. T4: TRUE_BEDROCK only for t = 0 within the stated numerical system; no general bedrock conclusion.
