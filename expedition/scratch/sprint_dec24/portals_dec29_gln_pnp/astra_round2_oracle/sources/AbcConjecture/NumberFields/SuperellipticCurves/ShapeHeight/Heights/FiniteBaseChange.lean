module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Statements.Places
public import AbcConjecture.NumberFields.UniformBoundedness.Reduction.FiniteHeightExtension

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.Frame.Heights

open NumberField

theorem finiteBaseChange : FiniteBaseChange := fun F L _ _ _ _ _ _ _ x hx => by
  simpa only [FinitePlace.coe_apply] using
    AbcNumberFields.UniformBound.NonarchHeightMap.finsum_log_iSup (K := F) (L := L) x hx

end AbcNumberFields.CurveCount.Frame.Heights
