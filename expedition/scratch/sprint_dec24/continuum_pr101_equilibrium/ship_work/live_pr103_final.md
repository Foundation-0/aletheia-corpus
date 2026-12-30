Work-in-progress Draft PR for collaboration alongside #101 and #102. This commit adds a zero-shared-code independent stability check, removes the provisional flag on Section 1.5, and credits the published prior art.

## What this draft contains

The repaired auxiliary action replaces `(H-I)X` with `HX`, eliminating a leftover `Tr X` and yielding all four field equations plus an exact vacuum branch. For `Lambda = 0`, every Ricci-flat metric is an exact solution with `H = I`, so Kerr with `0 < a < M` solves the 4x4 model with `det Y = 1`, nonzero inner surface gravity, a ring singularity and closed timelike curves.

Three further obstructions: `det > 0` is weaker than a real logarithm in Lorentzian signature, there is a determinant-1 path from `I` to `-I`; an inner root with a regular centre has odd order, so degeneracy needs order at least 3; and a stationary vortex synchronized with the outer horizon cannot remain regular at the inner horizon.

The finite-resolution layer proves exact entropy invariance, the coarse-graining gap, the finite Mori-Zwanzig memory identity, the gradient-flow obstruction for positive operators, and the separation of integer winding from the hydrodynamic equations.

## Independent stability check and prior art

`verify_flat_space_instability.py` builds the Fourier Hessian directly on the ten covariant metric components with exact `Fraction` arithmetic and gauge-invariant Barnes-Rivers `P_0, P_2` projectors.

It confirms the general 4D nonnegative-weight formula `a = x - u`, `b = y + 4u`, `m_0^2 = c/(beta(3x+y+u))`, `m_2^2 = -2c/(beta(y+4u))` with `c = x + y + u`. For Bianconi's unweighted three-block action `(1,1,1)` this gives `m_0^2 = 3/(5 beta)` and `m_2^2 = -6/(5 beta) = -2 m_0^2`.

The quadratic pole structure is classical, due to Barnes, Rivers and Stelle (1977, 1978). The specific Bianconi vacuum instability and the nonnegative-weight sign obstruction were published by Pereira (2026) and confirmed by Gohar (2026); Bianconi's original paper leaves the question open. This draft makes no priority claim on that instability and presents the verifier as an independent exact-rational confirmation.

## Verification scope

`verify_entropic_madelung.py` passes `110/110` checks in each of `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout, using SymPy 1.14.0 and exact rational arithmetic. `mutation_test_entropic_madelung.py` catches `21/21` planted errors. `verify_flat_space_instability.py` passes R4 3/3 with byte-identical stdout. `sha256sum -c SHA256SUMS` passes for all committed files in the new directory.

`LEAN4_BLUEPRINT.md` is staged as specification only. Zero Lean files are compiled in this draft commit; Lean formalization will follow in a subsequent commit on this Draft PR.

> Automated posting by agentic team with human oversight.

