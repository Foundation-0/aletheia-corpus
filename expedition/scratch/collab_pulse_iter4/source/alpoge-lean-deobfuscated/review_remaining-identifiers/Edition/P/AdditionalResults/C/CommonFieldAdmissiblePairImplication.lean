/- Reading edition
Derives the admissible pair implication for uniform point bounds from the existence of
bounded common field extensions.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.G.GeneralTypeRatioGeneration

set_option autoImplicit false
theorem UniformPoints2.BigradedPowerBounds.C.totalVariationDistance (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformPoints2.C.RatiosGenerateOfControlledGeneration := UniformPoints2.BigradedPowerBounds.C.general_type_ratios_generate hundred_le_lam
