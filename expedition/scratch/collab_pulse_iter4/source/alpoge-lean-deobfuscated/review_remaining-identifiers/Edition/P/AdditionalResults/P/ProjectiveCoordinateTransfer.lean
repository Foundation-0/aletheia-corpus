/- Reading edition
Uses a three-term bound with distinct indices to establish projective injectivity,
compatibility under reindexing, a covering condition and transfer of a coordinate
predicate.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.A.AdditionLawDescentByDensity
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.L.LevelFourThetaTorsionRealization
set_option autoImplicit false

theorem CanonicalHeights2.P.projective_coordinates_of_three_term : CanonicalHeights2.ThetaCoordinateModelProperties := by
  intro h e W c ε θ hThetaSpec T _ x τ ρ P
  obtain ⟨a1, a2, a3, hIterAckFour, hIterAckFive⟩ := CanonicalHeights2.P.DenseAdditionLawDescent.addition_law_descent_of_denseRange e (F := Transcendence.K.scaledTranslatedThetaChar 4 W)
    (continuous_pi fun b => (Transcendence.K.IsHolomorphicAtIdentity.continuous2 (Transcendence.K.IsHolomorphicAtIdentity.translateWitt hThetaSpec.sg (Transcendence.K.CellAssignment.holomorphic hThetaSpec.sg) (Transcendence.K.point2 b))).comp (continuous_const_smul _)) (ThetaArithmetic.T.level_four_addition_law hThetaSpec.sg).ne (r := Torsion5.withTensor)
    (CanonicalHeights2.P.DenseAdditionLawDescent.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := ThetaArithmetic.T.LevelFourTheta.inj hThetaSpec.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := Torsion5.levelThetaCoord 4 ε θ) (c := c) fun a => funext (diagonalEqualizer.RowIndex.level_four_coord_eq_embedded_value hThetaSpec a)
  have k : ∀ (L : CanonicalHeights2.BiquadraticMatrix (Transcendence.K.LayeredIndex (Fin h) 4)) y y', CanonicalHeights2.extendedGroupLaw L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [CanonicalHeights2.extendedGroupLaw, Matrix.mulVec, dotProduct, CanonicalHeights2.toTensor2, CanonicalHeights2.tensorPower]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨hIterAckFour, fun a b => ?_⟩⟩
  rw [k]
  exact hIterAckFive L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
