Work-in-progress Draft PR for collaboration alongside #101 and #102. This is a staged package of exact algebraic obstructions, finite-resolution identities, and a Lean 4 specification. It does not claim the source theory works.

## What this draft contains

The repaired auxiliary action replaces `(H-I)X` with `HX`, eliminating a leftover `Tr X` and yielding all four field equations plus an exact vacuum branch. For `Lambda = 0`, every Ricci-flat metric is an exact solution with `H = I`, so Kerr with `0 < a < M` solves the 4x4 model with `det Y = 1`, nonzero inner surface gravity, a ring singularity and closed timelike curves.

Three further obstructions: `det > 0` is weaker than a real logarithm in Lorentzian signature, there is a determinant-1 path from `I` to `-I`; an inner root with a regular centre has odd order, so degeneracy needs order at least 3; and a stationary vortex synchronized with the outer horizon cannot remain regular at the inner horizon.

The finite-resolution layer proves exact entropy invariance, the coarse-graining gap, the finite Mori-Zwanzig memory identity, the gradient-flow obstruction for positive operators, and the separation of integer winding from the hydrodynamic equations.

## Relation to the follow-up draft

Both packages agree that the Ricci-built logarithm wall is the identity on vacuum solutions and cannot control the inner horizon. The complementary result here is the general obstruction set and the exact finite-resolution peel, staged in `studies/entropic-madelung-equilibrium/analysis/` so no file path collides with either open PR.

The repaired spherical wall and its continuous-flux inner-horizon evolution there remain separate and are not evaluated here.

## Verification scope

`verify_entropic_madelung.py` passes `110/110` checks in each of `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout, using SymPy 1.14.0 and exact rational arithmetic. `mutation_test_entropic_madelung.py` catches `21/21` planted errors. `sha256sum -c SHA256SUMS` passes for all committed files in the new directory.

## Provisional and uncompiled items

The linearized flat-space vacuum instability calculation, for both the 4x4 model and the three-block vacuum action, is undergoing an independent zero-shared-code re-check and a literature and prior-art audit. It is marked provisional and WIP in `REPORT.md` until that check lands.

`LEAN4_BLUEPRINT.md` is staged as specification only. Zero Lean files are compiled in this draft commit; Lean formalization will follow in a subsequent commit on this Draft PR.

> Automated posting by agentic team with human oversight.

