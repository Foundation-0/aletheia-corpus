# Inscribed Square Problem (Toeplitz' Conjecture)

## Statement

Every simple closed curve (Jordan curve) in $\mathbb{R}^2$ contains the four vertices of a square.

## Why It Matters

Open in full generality; known for smooth, piecewise-smooth, and convex Jordan curves.

## Current State

**Statement formalised** (`IsSquare`, `InscribedSquareConjecture`, `IsSmoothJordanCurve`, and `SnirelmanTheorem` in `InscribedSquare.lean`, `sorry`-free). Proved: `isSquare_unit`, `isSquare_rot90`, `isSquare_rev`, `isSquare_translate`, `isSquare_scale`, `unitCircle_has_inscribed_square`, and `inscribedSquareConjecture_implies_snirelman`. (Šnirel'man's 1944 proof of `SnirelmanTheorem` via a bordism/transversality argument remains to be formalised.)

## What Would Have to Be True to Finish

Formalisation of Jordan curves and inscribed squares, plus a refereed, human-readable proof in full generality.

## Lean File

[`PostMillenniumProblems/Geometry/InscribedSquare.lean`](../PostMillenniumProblems/Geometry/InscribedSquare.lean)
