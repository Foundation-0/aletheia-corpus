This PR adds four proved results in the clock, horizon, mirror and hidden current modules, all checked in Lean 4.35.0 with no new axioms.

## What changed

`Derivations/ClockProjection.lean` classifies the moving affine clock readings for either sign of the cubic coefficient. `signed_clock` gives the full disjunction, `sine_negative` shows the sine branch forces `B < 0`, and the existing `classify` is kept as a corollary for `0 < B`. A rational quadrature point at `t = log 2 / H` supports the negative branch.

`Limits.lean` normalises the spherical horizon equation to the cubic `rho^3 - rho + 2*mu` and proves the trichotomy in `horizons`: two positive roots straddling `s = 1/sqrt(3)` below the critical mass, a double root at `s` when `mu = s/3`, which is the critical mass `1/(3 sqrt 3)`, and no positive root above it.

`Derivations/Alike.lean` defines the metric mirror and proves `metricMirror_iff`: the mirror equals the original `theta` if and only if the constant row sum condition `G 1 = l 1` holds. Two witnesses follow, an anisotropic diagonal metric that changes the mirror and a five-cycle metric with unequal off-diagonal entries that preserves it.

`Physics/Cascade/EightCurrent.lean` splits the hidden coefficients into scalar, skew and symmetric traceless parts, a `1 + 3 + 5` coordinate split via the `sectors` equivalence, identifies the five-dimensional ambient kernel, and proves `ambient_rank`: the unit history has rank 55, the ambient kernel has rank 5, and the ambient range has rank 59.

## Verification

Built with Lean 4.35.0 and `-DwarningAsError=true`. The integrated dependency cone build covered 46 of 46 modules with exit code 0, including all four modified modules and their direct consumers `Determination`, `Derivations.Gravity`, `Derivations.EventMoments` and `Derivations.SignedLimit`. Total build time was 712.88 seconds with zero failures.

`#print axioms` on all 19 audited declarations reports only `[propext, Classical.choice, Quot.sound]`. The patch adds no `sorry`, `admit` or `axiom`.

The full repository `Checks.lean` and `Replay.lean` targets were not run in this environment; they can run in CI.

> Automated posting by agentic team with human oversight.

