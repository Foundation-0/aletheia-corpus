# The Zeroth Law of Turbulence

Source: <https://johncarlosbaez.wordpress.com/2026/12/29/post-millennium-problem-5/>

## Statement

For typical (probabilistic) initial data of the 3D Navier–Stokes equations, prove:
1. **Generic regularity:** solutions are smooth for all time with probability 1, and
2. **The zeroth law:** energy dissipation is bounded below by a positive constant independent of viscosity.

(The probabilistic setting is essential, as the zeroth law fails for special initial data.)

## Why It Matters

Successor to the Navier–Stokes Existence and Smoothness problem, capturing the fundamental scaling law of turbulent fluid flow.

## Current State

**Stated** in [`PostMillenniumProblems/PDE/ZerothLawOfTurbulence.lean`](../PostMillenniumProblems/PDE/ZerothLawOfTurbulence.lean) (`0` `sorry`s):

- Formalized `GenericRegularity3DNS`, `ZerothLawOfTurbulence`, and `PostMillenniumProblem5`.
- Proved (`sorry`-free): `kineticEnergy_nonneg`, `dissipationRate_nonneg`, `lerayHopf_bounds`, and `zeroth_law_implies_enstrophy_blowup` (the zeroth law forces enstrophy $\Omega_\nu \to +\infty$ as $\nu \to 0^+$).

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts (per Baez's rules), together with a concrete construction of `NavierStokes3DModel` and proofs of `GenericRegularity3DNS` and `ZerothLawOfTurbulence`.

## Lean File

- [`PostMillenniumProblems/PDE/ZerothLawOfTurbulence.lean`](../PostMillenniumProblems/PDE/ZerothLawOfTurbulence.lean)
