# Confinement and Chiral Symmetry Breaking

Source: <https://johncarlosbaez.wordpress.com/2026/12/28/post-millennium-problem-4/>

## Statement

Prove the existence and uniqueness of quantum chromodynamics (QCD) with gauge group $SU(3)$ and two flavours of massless quarks as a quantum field theory obeying the usual axioms, together with its particle spectrum:
- the only massless particles are three spin-0 pions, and
- the lightest stable baryon-number-1 particles are two spin-1/2 nucleons of equal mass.

(Confinement is implicit in this spectrum.)

## Why It Matters

Successor to the Yang–Mills Existence and Mass Gap problem, explaining why quarks are confined into hadrons and how chiral symmetry is spontaneously broken.

## Current State

**Stated** in [`PostMillenniumProblems/Physics/ConfinementChiralSymmetry.lean`](../PostMillenniumProblems/Physics/ConfinementChiralSymmetry.lean) (`0` `sorry`s):

- Formalized `QFTModel`, `HasThreeMasslessPions`, `HasTwoEqualMassNucleons`, and `PostMillenniumProblem4`.
- Proved (`sorry`-free): `goldstoneCount_eq` ($\dim(SU(N_f)_L \times SU(N_f)_R) - \dim(SU(N_f)_V) = N_f^2 - 1$) and `goldstoneCount_two_flavours` ($N_f = 2 \implies 3$ massless pions).
- Proved (`sorry`-free) in [`PostMillenniumProblems/Physics/Goldstone.lean`](../PostMillenniumProblems/Physics/Goldstone.lean): `goldstone_no_mass_gap` (abstract Haag–Kastler Goldstone theorem under the charge-stabilisation hypothesis) and `goldstone_fails_without_stabilisation` (counterexample when stabilisation is dropped).

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts (per Baez's rules), together with a concrete construction of $SU(3)$ QCD with two massless quark flavours and a proof of `PostMillenniumProblem4`.

## Lean File

- [`PostMillenniumProblems/Physics/ConfinementChiralSymmetry.lean`](../PostMillenniumProblems/Physics/ConfinementChiralSymmetry.lean)
- [`PostMillenniumProblems/Physics/Goldstone.lean`](../PostMillenniumProblems/Physics/Goldstone.lean)
