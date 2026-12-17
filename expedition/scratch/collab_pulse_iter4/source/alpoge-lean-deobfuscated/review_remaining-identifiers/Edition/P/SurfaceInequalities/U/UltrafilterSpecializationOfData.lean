/- Reading edition
Proves that well-formed data over a function field remain well-formed after specialization
along an ultrafilter, with the discriminant data mapped accordingly. The proof uses that
the genus is at least two.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem specialization_preserves_wellformed : AdmissibleSpecializationStep2 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D hDMem hD
  subst hDMem
  have hg : 2 ≤ genus2 k₀ F₀ := hD.genus2 ▸ hD.low.1
  have hSpec := sp.forms2 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).branchCoordinates ν = (D.branchCoordinates ν).map (φ i) := by
    filter_upwards [eventually_extension_map hσ D.Q (D.G ν 2), eventually_extension_map hσ D.Q (D.G ν S.n₀), eventually_extension_map hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      eventually_extension_map hσ D.Q (D.G ν S.n₁), eventually_extension_map hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      eventually_extension_map hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.input_bound_double_exp I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (IsSectionBasis.mem_of_inputs ((hD.cell ν).2.2 2 (mem_three_point_weights _ _).1) j)] with i h1 h2 h3 h4 h5 hScaledHeight4 h7 hLeadingSpace hDeltaThreshold
    simp only [← h7, (X i).hD, mul_one] at hLeadingSpace
    simp only [AuxiliaryFrameData.branchCoordinates, AuxiliaryFrameData.push, LaurentFiltrations.map, h1, h2, h4, h5, hScaledHeight4, hLeadingSpace, h3, hDeltaThreshold]
    rfl
  filter_upwards [eventually_all.mpr hc, eventually_extension_map hσ D.Q' D.f, eventually_extension_map hσ D.Q₁ D.f₁, eventually_eval_coordinate_map hσ hX D.Q, eventually_eval_coordinate_map hσ hX D.Q',
    eventually_eval_coordinate_map hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.selection4 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, eventually_range_points_eq sp hl hσ hX hD.progressionPlaces.1,
    eventually_range_points_eq sp hl hσ hX hD.progressionPlaces.2.1, eventually_range_points_eq sp hl hσ hX hD.progressionPlaces.2.2, eventually_index_weight_eq sp hl hX,
    eventually_all.mpr fun ν => hl.const.eventually_ne_zero2 (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.eventually_ne_zero2 (hD.cell ν).2.1).and
      (hl.const.det ((D.branchCoordinates ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (hSpec w).2 hg
      (by have := mem_weights_bounds hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (hSpec S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (hSpec 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.eventually_map_zero2] with i h1 h2 h3 h4 h5 hScaledHeight4 h7 hLeadingSpace hDeltaThreshold hLogRatio3 hThresholdStep h12 h13 hVolumeAxioms hGeometricPointStep hSpecializationStep hBoundB4 hMapOne2 hPow19
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).toAuxiliaryCoordinates = D.toAuxiliaryCoordinates.map (φ i) := by
    simp only [AuxiliaryFrameData.toAuxiliaryCoordinates, AuxiliaryCoordinates2.map, funext h1]
    simp only [AuxiliaryFrameData.push, h2, h3, h4, h5, hScaledHeight4]
  refine ⟨⟨hD.low, h7.trans hD.genus2, hLeadingSpace.mpr hD.branch, ⟨hDeltaThreshold, hLogRatio3, hThresholdStep⟩, ?_, fun ν => ⟨h13 ν, ?_, hGeometricPointStep ν⟩, ⟨hSpecializationStep, hBoundB4⟩,
    ?_⟩, hn⟩
  · have := hD.vanishing_weights
    simp only [IsEvaluationBound, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (hVolumeAxioms ν).1 ((hVolumeAxioms ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ hPow19 hMapOne2),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ hPow19 hMapOne2)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
