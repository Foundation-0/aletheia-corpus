/- Reading edition
Derives the stated coordinate reduction condition from the left base supplement by
decomposing the dimension parameter and obtaining auxiliary field data.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.H.HypersurfaceDerivationFrames

set_option autoImplicit false
namespace UniformPoints2.CoordinateBoundAssembly
theorem hBoundE2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.smoothHypersurfaceDominates := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := exists_bounded_coordinate_ratio_family (k := k) hσ ξ
  obtain ⟨q, u, D, f, coordForm, hCoord, r⟩ := hermitianDomain2 h s hDualDerivations l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, coordForm.tb,
    Matrix.ext fun i j => (coordForm.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, hCoord, r⟩
end UniformPoints2.CoordinateBoundAssembly
