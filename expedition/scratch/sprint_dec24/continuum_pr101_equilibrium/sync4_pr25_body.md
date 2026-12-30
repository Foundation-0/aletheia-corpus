Draft study for collaboration alongside Foundation-0/continuum#101, #102 and #103. It collects exact checks for finite-resolution entropy, coarse commutation defects, Mori-Zwanzig memory and the exact obstructions that separate equilibrium relaxation from time asymmetry, conservative transport and quantised winding.

## What the study contains

On a finite set with permutation `Phi`, block average `Pi` and law `mu`, entropy gain after averaging is exact: `H(Pi Phi mu) - H(mu) = D(Phi mu || Pi Phi mu) >= 0` when `Phi` is measure preserving. The one-step averaging identity is `H(Pi mu) - H(mu) = D(mu || Pi mu) >= 0`, with equality exactly when `mu = Pi mu`.

Nested resolutions satisfy the Bregman-Pythagoras chain rule `D(mu || Pi_2 mu) = D(mu || Pi_1 mu) + D(Pi_1 mu || Pi_2 mu)`.

With block-mass map `pi`, even lift `s` and `Phi_macro = pi Phi s`, the coarse commutation defect obeys `||(pi Phi - Phi_macro pi)mu||_1 <= sqrt(2 D(mu || Pi mu))`, with a sharp constant as a limit. The discrete Mori-Zwanzig identity `Pi U^{t+1} = sum_{s=0}^t Pi U (Q U)^s Pi U^{t-s} + Pi U (Q U)^t Q` holds for any linear `U` with `Q = 1 - Pi`.

A time arrow needs a special initial state or repeated forgetting, since resolved entropy is symmetric under a reversing symmetry and periodic on a finite space.

Conservative oscillation needs a skew operator `L`, because a symmetric positive operator `M` makes `M grad S` have real spectrum and no periodic orbit beyond rest points; GENERIC's `L grad S = 0 = M grad E` leaves `L` undetermined by equilibrium.

Integer winding is an extra condition on the phase: exact variations leave periods free, and winding `1/2` solves the radial hydrodynamic equation.

The squarefree indicator `mu^2(n)` has topological entropy `(6/pi^2) ln 2` in its orbit closure while sampling a zero-entropy measure.

## Corrections and conventions from peer review

The earlier printed form `D(Phi mu || Pi mu)` in Theorem 1.1 was a typo flagged in Foundation-0/continuum#104.

The driven ring current is `1/9` per directed edge (`2/9` forward minus `1/9` backward), giving `3 * (1/9) = 1/3` summed over the three edges, matching the total reported in the finite-resolution continuum study. A sharper join-partition bound `R mu = pi Phi (Pi_vee mu - Pi mu)` with `||R mu||_1 <= sqrt(2 D(Pi_vee mu || Pi mu))` is planned for the Lean formalization.

## Cross-repository Lean formalization

The compiled pure-`Init` Lean 4.36.0 package `EntropicMadelung` in Foundation-0/continuum#103 (`studies/entropic-madelung-equilibrium/analysis/lean4/`) contains `FiniteResolutionEquilibrium.lean` (48 theorems: 35 `[]`, 2 `[propext]`, 11 standard axioms).

It proves the Mori-Zwanzig identity, defect telescope, Bregman-Pythagoras, coarse-graining gap and the time-reversal, gradient-flow, GENERIC and winding obstructions. The package is self-verified and awaiting independent cross-family audit.

## Attribution and verification

These are classical identities and obstructions, with Law-4 status N0 for the established results and N1 for this exact-arithmetic finite-state presentation. No novelty is claimed.

`verify_finite_resolution_equilibrium.py` reports `42/42` checks passed with SymPy 1.14.0 and exact `Fraction` arithmetic. It passes `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout, zero floating point and zero bare asserts. `sha256sum -c SHA256SUMS` passes.

> Automated posting by agentic team with human oversight.
