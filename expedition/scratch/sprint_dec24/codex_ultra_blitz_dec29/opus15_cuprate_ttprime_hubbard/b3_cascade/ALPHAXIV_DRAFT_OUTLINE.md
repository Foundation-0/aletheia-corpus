# Paper outline: exact certified lower bounds for the cuprate t-t'-U Hubbard model

Publication-ready outline. All numbers are the verified exact values from the
source report and ship receipt.

## Working title

Exact rational lower bounds for the doped t-t'-U Hubbard model on the infinite
square lattice, certified in a proof assistant kernel

## Abstract

We prove exact rational lower bounds on the energy per site of the Hubbard
model with nearest-neighbour hopping t = 1, diagonal hopping t' and
interaction U = 8 at density n = 7/8 on the infinite two-dimensional square
lattice.

For t' in {-1/4, -1/5, 0, +1/5} every translation-invariant state satisfies
e >= B with B an explicit fraction, for example
B = -10269171417025832604750499 / 12089258196146291747061760 at t' = -1/5.

Each bound is proved twice from one certificate: by an independent verifier
using integer and rational arithmetic only, and by a Lean 4.37.1 kernel whose
sources import only Init.

## 1. Introduction

- The doped Hubbard model as the minimal model of cuprate physics, and the role
  of diagonal hopping t' in particle-hole asymmetry.

- Why rigorous lower bounds matter: variational numerics give upper bounds,
  while exact lower bounds certify how far any method can fall.

- Contributions: four exact bounds from one shared operator basis, plus kernel
  certification of every fraction.

## 2. The D4 CAR operator-basis SOS framework

- Hamiltonian and sign convention; dispersion
  epsilon(k) = -2t(cos kx + cos ky) - 4t' cos kx cos ky.

- The canonical anticommutation relations (CAR) as the only algebraic input.

- Operator basis: 125 orbits of E(D) c_r with up to five fermion operators and
  sites within distance 5 of the origin, from one joint pruning of a 150-orbit
  family.

- Symmetry reduction: translations, D4 (the point group of the square, five
  irreps), SU(2) spin and U(1) charge; two sectors, ten blocks of sizes
  125, 63, 108, 78 and 186.

- Sum-of-squares positivity: integer factors L L^T with positive integer
  pivots.

## 3. Exact rational LDL and Cholesky rounding

- The semidefinite solution is rounded to exact rationals; the scale
  5 * 2^78 (t' = +1/5 and t' = -1/5) or 2^80 (otherwise) makes the Hamiltonian
  integral.

- LDL^T with D = L_ii^2: every pivot is a positive integer, so positivity is
  exact and carries no floating-point content.

- The claimed numerator is the smallest integer that passes; every kernel
  statement was pre-evaluated in Python before formalisation.

- Certificates are 408 to 416 kB compressed; final solves used 0.85 to 1.4 GiB
  under a hard memory cap.

## 4. Cuprate particle-hole asymmetry across t'

- The four-point sweep t' in {-1/4, -1/5, 0, +1/5} on one shared basis, so
  differences reflect the model rather than the numerics.

- Exact bounds table (the four fractions from the registry entry).

- Concavity corollary: e(t') >= -0.855754265185 on the whole interval
  [-1/4, 0].

- Particle-hole map: e(t', 9/8) = e(-t', 7/8) + 1 at U = 8, giving
  e(-1/5, 9/8) >= 0.109710580298 and e(+1/5, 9/8) >= 0.150554049685.

- What is and is not proved: different lower bounds do not by themselves prove
  different energies in the thermodynamic limit. The exact asymmetry proved is
  on the open 2x2 cluster with 3 electrons:
  E0(+1/5) < -2.447309654447 < -2.225462227993 < E0(-1/5).

## 5. Comparison to benchmark numerics

| source | t' | energy per site | rigorous for infinite lattice |
|---|---|---|---|
| this work (lower bound) | -1/5 | -0.849445950315 | yes, exact |
| Pfaffian backflow, 32x32 torus (Chen 2026, arXiv:2611.16430 Table 1) | -0.2 | -0.74569(1) | no |
| MR-nVAFQMC, 32x32 torus (same table) | -0.2 | -0.7476(37) | no |
| NN-fPEPS, 32x32 torus (same table) | 0 | -0.75677(1) | no |
| AFQMC / DMRG (LeBlanc et al., arXiv:1505.02290 Table V) | 0 | -0.766(1) / -0.759(4) | no |
| Han, K = 7 (arXiv:2006.06002 Table 2) | 0 | -0.867 | numerical |

- The t' = 0 bound improves on the earlier exact certificate by
  0.008254647432 and on the K = 7 value by 0.011245734.

- A sandwich with exact finite-cluster upper bounds (open 2x2 and 4x2 clusters)
  excludes sign and normalisation errors but does not measure tightness.

## 6. Pure-Init Lean kernel certification

- Lean 4.37.1; sources import only Init, with no sorry, no added axiom and no
  native_decide.

- Four root modules (TpM15, Tp0New, TpM14, TpP15); 4 of 4 pass lake build and
  4 of 4 pass leanchecker --fresh, every run exiting 0.

- Negative controls: 24 corrupted statements evaluate to false and 24 flipped
  statements are rejected; axioms are a subset of
  {Classical.choice, propext, Quot.sound}.

- Independent verifier: three interpreter modes with byte-identical output,
  353 of 353 mutations rejected, 8 of 8 corrupted files rejected.

## 7. Discussion and open directions

- Tightness: the t' = -1/5 bound sits about 0.104 per site below the best
  numerical estimate, so closing that gap is the main open problem.

- Half-filled n = 1 Mott regime, and larger 3x3 and 4x2 patches.

- Priority: a short search found no earlier rigorous bound with non-zero t';
  the search was not exhaustive.

## Reproducibility

All certificates, the verifier, the kernel sources and the hash manifests are
attached to the pull request:
https://github.com/Foundation-0/physics0/pull/36
