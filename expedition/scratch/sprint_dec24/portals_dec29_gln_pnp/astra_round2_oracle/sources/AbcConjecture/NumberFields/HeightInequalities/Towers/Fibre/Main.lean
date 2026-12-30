import AbcConjecture.NumberFields.Vojta.TripleExponential.Main
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.QuotientHeight
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.RootHeight
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.KernelMinor
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.InverseInRoot
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.FactorHeight
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.EtaleParameters
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GenericRelation
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.GenericDerivative
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.MinimalFactor
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.Generator
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelAtPoint

namespace AbcNumberFields.Extra.Towers.Fibre
open AbcNumberFields.V.Four

theorem fibreStages (laws : PolyDominatingIterateLaws) : FibreStages where
  laws := laws
  height := quotientHeights
  root := rootHeights
  kernel := kernelMinors
  inverse := inversesInRoot
  parameters := etaleParametersOf
  factor := factorHeightOf
  generator := generatorOf genericRelationOf genericDerivative minimalFactor
  model := AbcNumberFields.Extra.Towers.Fibre.modelAtPoint_of

end AbcNumberFields.Extra.Towers.Fibre
