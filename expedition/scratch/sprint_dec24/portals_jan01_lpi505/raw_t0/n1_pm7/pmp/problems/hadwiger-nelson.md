# Hadwiger-Nelson Problem

## Statement

Determine the chromatic number $\chi(\mathbb{R}^2, 1)$ of the unit-distance graph of the Euclidean plane: the minimum number of colors needed to color $\mathbb{R}^2$ so that no two points at Euclidean distance $1$ share the same color.

## Why It Matters

Currently $5 \le \chi(\mathbb{R}^2, 1) \le 7$; de Grey's 2018 construction of a finite 5-chromatic unit-distance graph raised the lower bound from $4$ to $5$.

## Current State

**Statement formalised with $4 \le \chi(\mathbb{R}^2, 1) \le 7$ proved** (`not_two_colorable`, `not_three_colorable` via the Moser spindle, `seven_colorable` via a 7-coloring of the hexagonal lattice, `four_le_of_HadwigerNelsonChromaticNumber` and `le_seven_of_HadwigerNelsonChromaticNumber`, `five_le_of_finite_non_four_colorable`, the soundness-proved RUP/DRAT clausal unsatisfiability checkers `checkRUP` / `checkRUP_unsat` and `checkDRAT` / `checkDRAT_unsat`, and the $\mathbb{Z}[\zeta_{42}]$ algebraic-to-Euclidean unit-distance bridge `ζ₄₂` / `phi42_root` / `embedZ42` / `z42NormSqEq49Sq` / `unitDist_embedZ42_of_normSqEq` in `HadwigerNelson.lean`; plus the 449-vertex Heule–Przybocki configuration `g449Coeffs`, `g449Points`, and `g449_five_le_chromatic` in [`G449.lean`](../PostMillenniumProblems/Combinatorics/G449.lean), conditional on the single named non-4-colourability hypothesis `hnf` certified externally by `lsr-check` in Heule and Przybocki, arXiv:2611.28518, all `sorry`-free).

## What Would Have to Be True to Finish

A formalisation of the unit-distance chromatic number and de Grey's 5-chromatic graph lower bound, plus a refereed, human-readable proof pinning $\chi(\mathbb{R}^2, 1)$.

## Lean Files

- [`PostMillenniumProblems/Combinatorics/HadwigerNelson.lean`](../PostMillenniumProblems/Combinatorics/HadwigerNelson.lean)
- [`PostMillenniumProblems/Combinatorics/G449.lean`](../PostMillenniumProblems/Combinatorics/G449.lean)
