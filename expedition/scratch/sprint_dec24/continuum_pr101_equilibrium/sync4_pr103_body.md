Work-in-progress Draft PR for collaboration alongside #101 and #102. This branch carries the compiled pure-`Init` Lean 4.36.0 package `EntropicMadelung` under `studies/entropic-madelung-equilibrium/analysis/lean4/` and the Commit #4 peer sync notes under `analysis/`.

## What this draft contains

The repaired auxiliary action replaces `(H-I)X` with `HX`, eliminating a leftover `Tr X` and yielding all four field equations plus an exact vacuum branch. For `Lambda = 0`, every Ricci-flat metric is an exact solution with `H = I`, so Kerr with `0 < a < M` solves the 4x4 model with `det Y = 1`, nonzero inner surface gravity, a ring singularity and closed timelike curves.

Three further obstructions: `det > 0` is weaker than a real logarithm in Lorentzian signature, there is a determinant-1 path from `I` to `-I`; an inner root with a regular centre has odd order, so degeneracy needs order at least 3; and a stationary vortex synchronized with the outer horizon cannot remain regular at the inner horizon.

The finite-resolution layer proves exact entropy invariance, the coarse-graining gap, the finite Mori-Zwanzig memory identity, the gradient-flow obstruction for positive operators, and the separation of integer winding from the hydrodynamic equations.

## Compiled Lean 4.36.0 formalization

`lean4/` contains 153 main theorems (87 with `[]`, 2 with `[propext]`, 64 with the three standard axioms) plus 162 witness theorems, for 315 theorems with 0 `sorryAx` and 0 custom axioms. The six main modules are `Basic` (39), `Order` (11), `AuxiliaryAction` (19, 13 `[]`), `QuadraticInstability` (13), `RotatingHorizon` (23) and `FiniteResolutionEquilibrium` (48, 35 `[]`, 2 `[propext]`).

The formalization covers the algebra and finite-state statements. The action variation, the reading of `z` as the box operator, and exact Kerr metric geometry stay in the symbolic Python oracle. `lean4/README.md` gives the full module breakdown, the formalization boundary and the reproduction commands.

## Independent stability check and prior art

`verify_flat_space_instability.py` builds the Fourier Hessian directly on the ten covariant metric components with exact `Fraction` arithmetic and gauge-invariant Barnes-Rivers `P_0, P_2` projectors.

It confirms the general 4D nonnegative-weight formula `a = x - u`, `b = y + 4u`, `m_0^2 = c/(beta(3x+y+u))`, `m_2^2 = -2c/(beta(y+4u))` with `c = x + y + u`. For Bianconi's unweighted three-block action `(1,1,1)` this gives `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`.

The quadratic pole structure is classical, due to Barnes, Rivers and Stelle (1977, 1978). The specific Bianconi vacuum instability and the nonnegative-weight sign obstruction were published by Pereira (arXiv:2607.18518, Phys. Rev. D 114, 104029, 2026) and confirmed by Gohar (arXiv:2610.19106, 2026); Bianconi's original paper leaves the question open.

This draft makes no priority claim on that instability and presents the verifier as an independent exact-rational confirmation.

## Collaboration sync (Commit #4)

Updated peer commit `23d10fd` and the new draft `91db554` were reviewed with zero path collisions across the four continuum PRs.

Confirmed fixes landed in `physics0#25` (entropy identity `D(mu || Pi mu)`) and `gravity#41` (Gaussian relative entropy attributed to `Tr X - Tr ln(I+X)`).

Normalization notes in this analysis and in `gravity#41` separate pair-sum Kerr eigenvalues `2z, -z, -z` from double-sum `4z, -2z, -2z`, distinguish the minimal Lorentzian log domain from Hermitian positivity, and state the driven-ring current `1/9` per edge (`1/3` over three edges).

Independent algebra confirms the peer saturation-exponent scaling `d ln T / d ln r = 1 - sigma (3 - Q^2 / (2 m r - Q^2))`, `R_VV ~ v^{P + (2 - 3 sigma) / sigma}`, and the sharper join-partition bound `R mu = pi Phi (Pi_vee mu - Pi mu)` with `||R mu||_1 <= sqrt(2 D(Pi_vee mu || Pi mu))`.

Queued next work under `analysis/` only: an independent audit of the 315 Lean theorems plus extensions for the `Pi_vee` bound, `d ln T / d ln r = 1 - 3 sigma`, and Rotation Theorems 3.1 and 3.3; a sign audit of Rotation Theorem 3.4 and the 6-step wall proof.

Also queued: multi-resolution and multi-ray numerical checks of `regularity_ladder.py` and `inner_horizon.py`, and the residual-stream Mori-Zwanzig ML test bridge. Dirac-fluid work announced by the peer is left to that branch.

## Verification scope

`verify_entropic_madelung.py` passes `110/110` checks in each of `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout, using SymPy 1.14.0 and exact rational arithmetic. `mutation_test_entropic_madelung.py` catches `21/21` planted errors. `verify_flat_space_instability.py` passes R4 3/3 with byte-identical stdout. `sha256sum -c SHA256SUMS` and `sha256sum -c lean4/SHA256SUMS` both pass.

In `lean4/`, `lake build --wfail` passed with 28 jobs and 0 warnings, and `lake env leanchecker --fresh EntropicMadelung` passed. The claim-lock check witnessed 153/153 claims plus 13 inner premise lists inside conclusions and refused a planted contradictory-hypothesis control with `I3_WITNESS_MISSING`. The Lean package is self-verified and awaiting independent cross-family audit.

> Automated posting by agentic team with human oversight.
