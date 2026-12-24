/- Reading edition
Derives a formula for the derivative of filtration projectors along a family of nilpotent
operators from spectral projector facts applied to each fiber.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.P.ProjectorCommutatorDifferentialIdentities

set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem filtration_projector_deriv_of_spectral : SpectralProjectorFacts → FiltrationProjectorDeriv := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.hasSl2Weights_sumNumberOp s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (sl2Weight n) j) = partialProjectorSum n k T := fun T => map_sum _ _ _
  refine (ProjectorCommutatorCalculus.aeval_first_order_expansion (N := N) ((ProjectorCommutatorCalculus.isBigO_linear_sub (θ s) s).sub (ProjectorCommutatorCalculus.isBigO_antilinear_sub (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (sl2Weight n) j)).congr_left fun t => ?_
  · rw [ProjectorCommutatorCalculus.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨hWtLow, hWtHigh, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, ProjectorCommutatorCalculus.commutator_partial_projection_sum (fun j => prob n j (N s)) _ _ o x0 x1 hWtLow hWtHigh k (P := partialProjectorSum n k (N s)) rfl]

end ProjectiveVarieties2.OperatorModel
