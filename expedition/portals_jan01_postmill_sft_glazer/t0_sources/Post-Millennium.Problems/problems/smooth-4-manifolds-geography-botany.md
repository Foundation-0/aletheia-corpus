# Geography and Botany of Smooth 4-Manifolds

Source: <https://johncarlosbaez.wordpress.com/2026/12/30/post-millennium-problem-6/>

## Statement

1. **Geography:** Prove or disprove the $\frac{11}{8}$-conjecture for smooth, closed, simply-connected 4-manifolds.
2. **Botany:** Classify smooth 4-manifolds with a given intersection form up to diffeomorphism.

## Why It Matters

Successor to the Poincaré Conjecture, addressing the classification of smooth structures in dimension 4.

## Current State

**Stated** in [`PostMillenniumProblems/Topology/Smooth4Manifolds.lean`](../PostMillenniumProblems/Topology/Smooth4Manifolds.lean) (`0` `sorry`s):

- Formalized `FourManifoldInvariants`, `Smooth4ManifoldModel` (with Rokhlin's theorem $16 \mid \sigma$), `ElevenEighthsConjecture`, and `BotanyClassification`.
- Proved (`sorry`-free): `k3_satisfies_elevenEighths` (sharpness of the $\frac{11}{8}$-bound on K3) and `elevenEighths_implies_b2Plus_b2Minus_ge` ($16 b_2^\pm \ge 3 |\sigma|$).

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts (per Baez's rules), together with a concrete construction of `Smooth4ManifoldModel` and proofs/disproofs of `ElevenEighthsConjecture` and `BotanyClassification`.

## Lean File

- [`PostMillenniumProblems/Topology/Smooth4Manifolds.lean`](../PostMillenniumProblems/Topology/Smooth4Manifolds.lean)
