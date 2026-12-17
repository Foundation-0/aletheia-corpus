/- Reading edition
Proves that if a predicate has small density and holds on all preimages of a set B in a
finite quotient group, then the density of B is bounded accordingly.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)

theorem left_common_of_level_four_rigidity : IndexBoundStatement := by
  classical
  intro G Q _ _ _ π B K c lam hπ ⟨w, hw⟩ hB
  have h1 : ∀ x : Q, (Finset.univ.filter fun j : Fin K => x * π (w j) ∈ B).card ≤ c := by
    intro x
    obtain ⟨γ, rfl⟩ := hπ x
    refine le_trans ?_ (hw γ)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro j hj
    have hj' : π γ * π (w j) ∈ B := by simpa using hj
    exact hB _ (by rwa [map_mul])
  have h2 : ∀ j : Fin K, (Finset.univ.filter fun x : Q => x * π (w j) ∈ B).card = B.card := by
    intro j
    refine Finset.card_bij (fun x _ => x * π (w j)) (fun x hx => by simpa using hx)
      (fun x _ y _ h => mul_right_cancel h) (fun b hb => ⟨b * (π (w j))⁻¹, by simpa using hb, by simp⟩)
  have h3 : ∑ j : Fin K, (Finset.univ.filter fun x : Q => x * π (w j) ∈ B).card =
      ∑ x : Q, (Finset.univ.filter fun j : Fin K => x * π (w j) ∈ B).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc B.card * K = ∑ j : Fin K, (Finset.univ.filter fun x : Q => x * π (w j) ∈ B).card := by
        simp [h2, mul_comm]
    _ ≤ ∑ _x : Q, c := by rw [h3]; exact Finset.sum_le_sum fun x _ => h1 x
    _ = c * Fintype.card Q := by simp [mul_comm]

end Siegel2.uniformHeightOrSubspace
