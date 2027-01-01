import Ising.Shared.HighField.Operator.LimitConv

/-!
# AOO construction, stage S9: the finite-to-infinite passage

The finite scalars `c_L(U_{*,L})` of the layer tori converge to the infinite-volume scalar
`c(u_*)` at real anchor activities (A7 of the source).

The proof (files `AooLimitPush.lean` to `AooLimitConv.lean`) does not use the evaluator of the
source. It compares the torus maps with the infinite-volume maps through the periodisation
`P_L : X → {coefficient families on (ℤ/L)²}`, `‖P_L u‖_L ≤ ‖u‖`, and the algebra homomorphism
`Π_L` induced by the reduction `ℤ² → (ℤ/L)²` on the union algebras:

* for an interaction `v` supported on sets of diameter at most `D` and `D < L`, the rows of
  `P_L v` on the torus are EXACTLY the reductions `Π_L F_i(v)` of the infinite-volume rows;
* the exact torus moments satisfy every pivot identity, so the differences
  `Π_L Γ_A(v) - Γ_{π_L(A)}(P_L v)` satisfy the homogeneous moment recursion as long as no
  collision occurs, which gives `‖Π_L Γ_A(v) - Γ_{π_L(A)}(P_L v)‖ ≤ ρ^j` for `(1 + j) D < L`,
  `ρ = 21/43`;
* hence `‖R_L(P_L v) - P_L(R v)‖_L ≤ ρ^j ‖v‖ / 2` and `|c_L(P_L v) - c(v)| ≤ ρ^j ‖v‖`; by
  truncation and the `L`-uniform Lipschitz bounds this passes to all `u` in the ball of radius
  `1/4`, then to the iterates `R_L^k(0)`, `R^k(0)` by induction on `k`, and to the fixed points
  by the `L`-uniform iteration errors.

The argument works for every complex activity `|z| ≤ 1/32` (`aooLimit_aooCL_tendsto`).
-/

open Filter Topology

namespace Ising3D

/-- **[S9] Finite-to-infinite passage** at real anchor activities `0 < z ≤ 1/32`:
`c_L(U_{*,L}) → c(u_*)` as `L → ∞`. -/
theorem aooCL_tendsto {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℝ} (hz0 : 0 < z)
    (hz : z ≤ 1 / 32) :
    Tendsto (fun L : ℕ ↦ aooCL (L + 1) w z (aooUStarL (L + 1) w z)) atTop
      (𝓝 (aooC w z (aooUStar w z))) :=
  aooLimit_aooCL_tendsto hw0 hw1 (aooTorus_norm_ofReal_le hz0.le hz)

end Ising3D
