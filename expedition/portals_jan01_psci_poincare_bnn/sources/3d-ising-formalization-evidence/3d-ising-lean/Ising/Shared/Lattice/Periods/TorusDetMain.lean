import Ising.Shared.Lattice.Periods.CubicPhiMain

/-!
# The determinant `det (1 - t A_L)` of the torus and the lattice return product

For `L ≥ 3` let `A_L` be the adjacency matrix of the torus `(ℤ/L)³`, and let
`Φ(t) = exp (-∑_{m ≥ 1} u_m t ^ m / m) ∈ 1 + tℤ⟦t⟧` be the lattice return product (`cubicPhi`),
`u_m` being the number of closed walks of length `m` on `ℤ³` from the origin. Then

`[t ^ k] det (1 - t A_L) = [t ^ k] Φ(t) ^ (L³)` for all `k < L`

(`torusDet_coeff_eq`). In other words `det (1 - t A_L) ^ (1 / L³) → Φ` coefficientwise as
`L → ∞`, the coefficient of `t ^ k` being stationary for `L > k`.

The proof compares logarithmic derivatives: `t D' = -(∑_{m ≥ 1} tr (A_L ^ m) t ^ m) D` for
`D = det (1 - t A_L)` (`torusDet_logDeriv`), `t (Φ ^ N)' = -N (∑_{m ≥ 1} u_m t ^ m) Φ ^ N`
(`cubicPhi_derivative`, `cubicPhi_logDeriv_pow`), and `tr (A_L ^ m) = L³ u_m` for `m < L`
(`torusDet_trace_pow`): a closed walk of length `m < L` on the torus does not wind.

The threshold `k < L` is sharp (a remark, not formalised here): the six straight walks of
length `L` wind once around the torus, so `tr (A_L ^ L) = L³ (u_L + 6)` and the coefficients of
`t ^ L` of the two sides differ by `6 L²`.
-/

namespace Ising3D

/-- The matrix with entries `1` on the bonds of the torus and `0` elsewhere, over `ℤ[t]`, is
the adjacency matrix `torusDetAdj L ℤ` with constant polynomials as entries. -/
theorem torusDetAdj_map_C (L : ℕ) [NeZero L] :
    (Matrix.of fun a b : InfraSite L ↦
        if s(a, b) ∈ infraEdges L then (1 : Polynomial ℤ) else 0) =
      (torusDetAdj L ℤ).map Polynomial.C := by
  ext a b
  rw [Matrix.map_apply, torusDetAdj, Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **The determinant of the torus and the lattice return product**: for `L ≥ 3` and `k < L`,
the coefficient of `t ^ k` in `det (1 - t A_L)`, where `A_L` is the adjacency matrix of the
torus `(ℤ/L)³`, equals the coefficient of `t ^ k` in `Φ(t) ^ (L³)`. -/
theorem torusDet_coeff_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (k : ℕ) (hk : k < L) :
    ((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial ℤ)) -
        (Polynomial.X : Polynomial ℤ) •
          (Matrix.of fun a b : InfraSite L ↦
            if s(a, b) ∈ infraEdges L then (1 : Polynomial ℤ) else 0)).det.coeff k =
      PowerSeries.coeff k (cubicPhi ^ (L ^ 3)) := by
  rw [torusDetAdj_map_C]
  exact torusDet_coeff_eq_of_logDeriv hL cubicPhi_constantCoeff cubicPhi_derivative k hk

end Ising3D
