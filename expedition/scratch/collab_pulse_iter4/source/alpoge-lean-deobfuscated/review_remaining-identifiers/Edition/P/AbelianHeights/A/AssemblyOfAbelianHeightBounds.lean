/- Reading edition
Derives semistability from semiabelian reduction and proves
existence and uniqueness of a compatible group law on a Néron model.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

theorem semistable_model_bound_and_unique_compatible_group_law (hDualCriterion : DualNumberFieldCriterion) (hValRingExt : ValuationRingExtension) (inj : InjectiveOfAlgebraicOverRange) (con : GaloisActsTransitivelyOnLifts)
    (loc : ValuationAtMaximalIdeal) (hIntegralConst2 : IntegralAtZeroAndInftyConstant) (hArtinSchreierLift : ArtinSchreierLiftReduction) (hArtinSchreierDiff : ArtinSchreierDifferenceReduction) (hCharacterBound2 : CharacterBoundReduction)
    (hFrobenius8 : FrobeniusPlacesReduction) (tan : Tangent2) (hChartDichotomy : FinitePointsOrExceptionalChart) (cur : CurveDichotomyImpliesTorsion) (hCoprimeTorsion : CoprimeTorsionReduction) (hLift68 : Lift)
    (hCoordinates3 : Coordinates2) (gen : GenericFrobeniusReduction) (lan : LangReduction) (red : FrobeniusReductionFromLift) (hCharTorsion : CharTorsionReduction)
    (bas : BaseChangePointsEquiv) (tor : TorusTorsionReduction) (hTorsionArg : TorsionFiniteFromOpenSubgroup) (fib : SemiabelianTorsionReduction) (law : CommutativityReduction)
    (hQuasiFinite : QuasiFiniteOfFiniteFibers) (top : SemistableBoundReduction) (hUniqueGroupLaw : UniqueGroupLawReduction) : SemistableOfSemiabelianReduction ∧ UniqueCompatibleGroupLaw :=
  have p := hCoprimeTorsion hDualCriterion tan (cur hChartDichotomy)
  ⟨top bas p (fib p (hCharTorsion (hCharacterBound2 hIntegralConst2 (hArtinSchreierLift con loc) hArtinSchreierDiff) (hFrobenius8 con loc) (cur hChartDichotomy) hCoordinates3 (lan hValRingExt hLift68 (gen hDualCriterion inj)) (red hLift68))
    (tor bas) hTorsionArg) (law bas) hQuasiFinite, hUniqueGroupLaw bas⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
