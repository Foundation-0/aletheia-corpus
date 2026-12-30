module
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.RationalAdjunction
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleJacobianDeterminant
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.GoingDownPrime
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.LiftOfPrime
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.RelativeLiftAssembly

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffSharp.Adjunction
open AbcNumberFields.Extra.Effective.SharpAdjoin

theorem relativeLift : RelativeLift :=
  relativeLiftOfParts etaleDetNeZero goingDownPrime liftOfPrime

end AbcNumberFields.V.EffSharp.Adjunction
