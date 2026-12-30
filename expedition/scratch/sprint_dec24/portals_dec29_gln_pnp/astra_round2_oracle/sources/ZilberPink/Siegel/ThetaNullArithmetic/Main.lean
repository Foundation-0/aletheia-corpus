import ZilberPink.Siegel.ThetaNullArithmetic.Local.IntegralFunctions
import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.FixedModuloMaximalIdeal
import ZilberPink.Siegel.ThetaNullArithmetic.DiscriminantBound

set_option autoImplicit false

namespace SiegelZilberPink.ThetaNullArithmetic
open SiegelZilberPink.SiegelHeightBound
theorem all : (SiegelNullsSystem → FreenessAtLevelFourPrime) ∧ (F.ComplexAutomorphismExtension₂ → ConjugateValuations) ∧ (F.ComplexAutomorphismExtension₂ → RamifiedPrimeInertia) ∧ HighVanishingPrimesBound ∧ (F.ComplexAutomorphismExtension₂ → NormProductFormula) ∧ (ScaleAuxiliaryFunction.H3 → ScaleAuxiliaryFunction.P1 → FunctionValuesHouseBound) ∧
    (ScaleAuxiliaryFunction.IntegralOfMemPlaces → LocalDivisionAtPlace) ∧ (ThetaSystemHouseBound → EmbeddingCountDegreeBound → ScaleAuxiliaryFunction.IntegralOfMemPlaces → SiegelNullsSystem → MarkedPlaceCondition) ∧ DiscriminantRamifiedPrimesBound :=
  ⟨fre, conjugation₂, ram, big, prf, val_of, div_of, localIntegrality_of_houseBound, dsc⟩
end SiegelZilberPink.ThetaNullArithmetic
