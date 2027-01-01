# Exact Plücker-weight break

A real weighted design, built by rounding sample 389 of the float scan
(seed 7) to denominator 64 and correcting Parseval by the pencil
(A_C, F). F = sum_i w_i g_i g_i^T is positive definite.
The corrected atoms are γ_i = F^{-1/2} g_i, so sum w_i γ_i γ_i^T = I_3
and S_C = sum_{i in C} γ_i γ_i^T. Comparisons use fractions.Fraction.

Weights: 21/32, 3/32, 3/64, 1/64, 3/64, 9/64

Vectors g_i:
- g_0 = (-29/32, 1/8, -3/4)
- g_1 = (-41/32, 73/64, 65/64)
- g_2 = (73/32, 85/64, -103/64)
- g_3 = (-85/64, -7/2, 125/64)
- g_4 = (71/64, 7/16, -143/64)
- g_5 = (-1/8, 61/32, 59/64)

det F = 4264580617024689/4503599627370496 > 0.
Triple (0, 2, 5) satisfies A - (4/3) F positive semidefinite,
so λ_min(S_(0,2,5)) ≥ 4/3 > 1.
Twelve bisection steps give an upper bound on the det(S_C)-weighted
average of λ_min(S_C):
110924949664191851/121971117695754240 < 24/25 < 1.

Phi = max λ_min(S_C) ≥ 4/3, and the Plücker average is strictly below 1.
This design does not refute GtzWeighted 6 3. It refutes the claim that
the det(S_C)-weighted average of the twenty λ_min values is always ≥ 1.

