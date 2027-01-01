# Matrix Multiplication Exponent ($\omega = 2$)

## Statement

For every $\varepsilon > 0$, $n \times n$ matrix multiplication can be performed in $O(n^{2 + \varepsilon})$ arithmetic operations (i.e. $\omega = 2$).

## Why It Matters

Fundamental open problem in algebraic complexity; the best known upper bound is just under $2.372$. Strassen's rank-7 decomposition of the $2 \times 2$ matrix multiplication tensor is the foundational finite identity.

## Current State

**Statement formalised, supporting results proved** (`MatMulRank` as rank-at-most-`r` bilinear complexity, `matrixMulExponent` as the infimum of the `ω` admitting an `O(n^ω)` rank bound, `MatrixMultiplicationConjecture` as `matrixMulExponent R = 2`, all `sorry`-free). Proved: `strassenMul_eq_mul`, `matMulRank_two_seven`, `matMulRank_mono`, `matMulRank_mul`, `matMulRank_pow_two`, `matrixMulExponent_le_log2_7`, `matrixMulExponent_lt_three`, `matMulRank_ge_sq`, `two_le_matrixMulExponent`, and `matrixMulExponent_bounds` (over a field, `2 ≤ ω ≤ log₂ 7`). The exponent is stated here over an arbitrary `CommRing R` rather than restricted to fields (field independence is not formalised). The conjecture itself is open, as are Winograd's 1971 lower bound that 6 products do not suffice and every known upper bound below 2.372.

## What Would Have to Be True to Finish

Formalisation of the statement and Strassen's rank-7 identity, plus a refereed, human-readable proof of $\omega = 2$ (or a lower bound).

## Lean File

[`PostMillenniumProblems/Complexity/MatrixMultiplication.lean`](../PostMillenniumProblems/Complexity/MatrixMultiplication.lean)
