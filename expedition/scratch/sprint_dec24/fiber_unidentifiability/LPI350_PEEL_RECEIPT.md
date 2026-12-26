# LPI-350 verified source receipt

- Scope. A summary groups inputs into fibers. Exact recovery requires the target to be constant on every fiber.
- Sharp scalar errors. For a bounded nonempty fiber the midpoint attains half its diameter under two-sided absolute loss. A sound lower bound has worst shortfall at least the full diameter, attained by the fiber infimum before quotient LP edge and cap constraints.
- Other results. Conditional variance is the squared-loss floor. The restricted target rank counts the minimum additional linear measurements. Affine summaries on a cube admit matching primal and dual certificates.
- Evidence. 14 suites, 43,664 exact rational checks, 159 collision pairs, zero failures. The saved transcript supersedes the 43,658 count in the source writeup.
- Law 4. N0 general results, N1 local comparisons and counterexamples, zero N2.
- Lean source. 20 main theorems plus two scope controls. The brief lists 19. No admitted proofs or custom axioms.
- Recovery. factorization, twoPoint, twoPointMinimax, finiteFiberMinimax.
- Weighted loss. weightedRadius, centered, weightedPythagoras, weightedFiberMinimum, conditionalVariance.
- Calibration. dampingRisk, interiorGain, riskExcess, gainDisplacement, expectedRisk, riskCrossover, twoTermCrossover, plugInCrossover.
- Linear measurement. linearKernel, linearSplit, minimumSplittingRank.
- Controls. closedExample, premiseExample.

SHA-256 of the supplied files (the transcript is the three-mode digest).

- `0c72cec84abc912a56434fa5748c7ecb1b4d3fa831786891e5c4f8fa295cd5c1`  `FIBER_UNIDENTIFIABILITY_WHY_PEEL.md`
- `a97a4892682df7e6ea1836afac1b5b9909023f1e41e19f23241c8ce357bf5886`  `FiberUnidentifiability.lean`
- `1e5a4a9d24a57d4887a157f24f264e6b97a92650197f057fff05a9cfea0cfd02`  `verify_fiber_unidentifiability.py`
- `6115adec4e8592030241c42c988d238063df61cfa885ad893e81b3cadad66789`  `verify_fiber_unidentifiability.out`
