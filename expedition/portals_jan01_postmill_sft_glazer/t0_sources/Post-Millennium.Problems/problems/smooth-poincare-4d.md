# Smooth Poincaré Conjecture in Dimension 4

## Statement

Every smooth 4-manifold homeomorphic to $S^4$ (equivalently homotopy equivalent to $S^4$, by Freedman's theorem) is diffeomorphic to $S^4$.

## Why It Matters

Dimension 4 is the only dimension in which the smooth Poincaré conjecture remains open; it sits at the center of smooth 4-manifold topology alongside geography and botany.

## Current State

**Statement formalised** (`SmoothPoincare4DStandard` in `Smooth4Manifolds.lean`, the closed statement on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1` via `Homeomorph` and `Diffeomorph`, sharing the Rokhlin and $\frac{11}{8}$ machinery, `sorry`-free). The parameterised `SmoothPoincare4D` over `Smooth4ManifoldModel` is kept as the general form.

## What Would Have to Be True to Finish

A refereed, human-readable proof accepted by experts. The statement itself is formalised; a homotopy-sphere formulation would additionally need Freedman's topological Poincaré in dimension 4, which Mathlib does not have.

## Lean File

[`PostMillenniumProblems/Topology/Smooth4Manifolds.lean`](../PostMillenniumProblems/Topology/Smooth4Manifolds.lean)
