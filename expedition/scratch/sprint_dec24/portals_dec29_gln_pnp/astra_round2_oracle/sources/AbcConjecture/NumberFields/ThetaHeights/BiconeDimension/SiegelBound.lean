module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Main
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.SiegelSymplecticAction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.SiegelReduction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.MinkowskiReduction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Reduction.ImaginaryDeterminantMaximum

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem siegelReduction_proved : SiegelReduction :=
  siegelReductionOf_holds symplecticActionSiegel_holds minkowskiReduction_holds
    imagDetMaximum_holds

theorem siegelDimensionBound_proved : SiegelDimensionBound :=
  siegelDimensionBound_holds symplecticActionSiegel_holds siegelReduction_proved

end AbcNumberFields.ThetaHeights
