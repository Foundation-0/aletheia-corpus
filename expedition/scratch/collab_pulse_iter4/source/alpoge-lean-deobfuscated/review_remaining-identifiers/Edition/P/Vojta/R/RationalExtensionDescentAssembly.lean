/- Reading edition
Combines the substitution, cut, small polynomial, tangent step, level growth, height gap
and ratio bound components into the rational extension descent statement.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly.SubstMap

theorem rationalExtension_of_components (sectionFamily_exists : BaseRelationFromZeroSubstitution) (cut : CoordinateEliminationFromRegularity) (small : EliminationCoeffNormBound) (step : ForwardStepReduction2)
    (levels : ExtensionLevelGrowth) (hExtensionLevel : TerminalExtensionLevelBound) (hLevels : RatioConstraintReduction) (hFinalStep9 : ExtensionSelectionFromForwardStep) (final : BoundedRationalExtensionReduction) : RationalExtensionReduction :=
  fun cutData reg above => final reg above (hFinalStep9 (step sectionFamily_exists (cut cutData) small) levels (hLevels levels hExtensionLevel))

end ArithmeticCore.V.AtlasAssembly.SubstMap
