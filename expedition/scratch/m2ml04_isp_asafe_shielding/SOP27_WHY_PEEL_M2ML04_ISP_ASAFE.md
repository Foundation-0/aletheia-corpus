# Why the two protections separate

BEDROCK_MARKER: YES

The claims, counterexamples and scope are in PROOFS.md. The entries here identify the precise failure that motivates each restriction.

## L0 through L5

| Depth | Question | Reduction |
|---|---|---|
| L0 | What survived the two experiments? | Right masking tied two-sided masking at zero drift and kept more target fidelity. The guard removed every positive wrong coefficient, yet formatting mass rose 282 times. |
| L1 | Why did triangular shielding miss output changes? | It zeros the lower left block. The internal action is still arbitrary. At depth one scaling a protected vector already witnesses the failure. |
| L2 | What is actually free? | Every map from the free inputs into the protected output is invisible on protected inputs. It contributes exactly the squared norm of that block and at most min(r,u,d−u) extra rank on the same proposal. Both maximum ranks remain d−u without a proposal cap. |
| L3 | Why does the zero-weight answer still move? | Coefficients live on samples. Scores live in parameter space. Their projected Gram row maps all the coefficients into a log-probability slope. A correlation with the correct answer survives a zero own weight. |
| L4 | Can a single restriction enforce both requirements? | First project onto the kernel of protected input evaluation. In that space each monitored wrong score defines a halfspace. Intersect them before stepping. The certificate is feasibility plus a nonnegative combination of tight normals equal to the discarded component. It gives zero as the only feasible scalar step in the opposed scalar example. |
| L5 | Why stop there? | Linearity makes basis testing sufficient. Expanding squared distance proves the optimum, and differentiating log-sum-exp gives minus a variance for the curvature. Past these identities the unresolved quantities are the actual reachable inputs, measured gradient correlations, and reward calibration. Neither a vocabulary change nor an additional scalar clamp identifies them. |

## U-1 through U-5

| Lens | Neighbour test | Result |
|---|---|---|
| U-1 thresholds | Sweep all four positive quarter thresholds. Set the middle-tier count aside. | Middle advantage changes sign at α n₀ = (1−α)k. At equality it vanishes. Full credit keeps its weight. A lower threshold can erase an accepted negative weight. |
| U-2 dual transforms | Pull a signed symmetric pair through invertible nonsymmetric factors. Compare bilinear trace and the whitened lower bound. | 147 rational cases include six equalities. Arbitrary edits retain the absolute Cauchy bound. A negative spectral part at c below one breaks the signed formula. |
| U-3 modes | Preserve the metric split and then rotate just the two writes at fixed norm. | 1,000 exact zero pairs become 992 nonzero. Axis-preserving rotations account for the others. Nonnormal base products were separately tested through depth ten. |
| U-4 failures | Try activation closure, naive recentering, and probability safety by scalar sign. | ReLU leaks 1/2 squared energy, recentering creates +1/8, and one partial answer has projected slope +43/48. Even total wrong mass can rise. |
| U-5 opposite tests | Let partial credit predict access to success instead of rewarding a useless format. Also oppose the two wrong-score normals. | At p=1/10, s=1/100, α=3/4 the guarded route gradient keeps 337/3010 of the centred mean. The cone solver can collapse the entire step. A second independent free direction recovers slopes (−1,0,1). |

These are reductions and controls for the three claims, with no further independent emergence. FUTURE_BACK_UNLOCKS.md lists the empirical follow-ups.

SECOND_ORDER_EMERGENCE: NONE
