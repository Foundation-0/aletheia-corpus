module
public import AbcConjecture.NumberFields.Vojta.Bertini.FibrationPoints
public import AbcConjecture.NumberFields.Vojta.Bertini.DualDerivations
public import AbcConjecture.NumberFields.Vojta.Bertini.DerivationExtensionality
public import AbcConjecture.NumberFields.Vojta.Bertini.DiscreteValuation
public import AbcConjecture.NumberFields.Vojta.Bertini.Normalisation
public import AbcConjecture.NumberFields.Vojta.Bertini.DiscretePole
public import AbcConjecture.NumberFields.Vojta.Bertini.ValuationRings
public import AbcConjecture.NumberFields.Vojta.Bertini.JacobianIntegrality
public import AbcConjecture.NumberFields.Vojta.Bertini.MaximalMinor
public import AbcConjecture.NumberFields.Vojta.Bertini.TopFormContraction
public import AbcConjecture.NumberFields.Vojta.Bertini.IntegralElementBounds
public import AbcConjecture.NumberFields.Vojta.Bertini.FrameBound

@[expose] public section

namespace AbcNumberFields.V.Bertini

theorem framesBound : FramesBound :=
  framesBound_of dualDerivations derivationExt logDerivIntegral normalisation discretePole minorNeZero rootBound
    logPlaceOf logBertiniOf contractionOf framesBoundOf

theorem dualExists : DualExists := dualExists_of dualDerivations

theorem contraction : AbcNumberFields.V.Contraction := contraction_of_framesBound framesBound

end AbcNumberFields.V.Bertini
