/- Reading edition
Combines height, valuation, Lie algebra and matrix estimates to derive consequences of
theta comparison, a paired subspace bound and a further reconstruction input.
-/

import P.PureShimura.E.EffectiveThetaComparisonConsequences
import P.PureShimura.G.GaloisLevelBoundExport
import P.PureShimura.A.AckermannEffectiveHeightBounds

set_option autoImplicit false
namespace PureShimuraBounds2.EffectiveStabilizerBounds
theorem derive_theta_comparison_consequences (height_bound_of_offdiag : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology) (S : PureShimura2.Scheme2) : consequencesOfThetaComparison S := hSubstEval height_bound_of_offdiag S
theorem derive_paired_subspace_bound (f1 : ThetaMatrixArithmetic.pairedRowProduct) (lv : PureShimura2.F.CanonicalHeights2) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (minLie : PureShimura2.F.MinimalLieDomainProperties) (c2 : PureShimura2.F.hTwoLeC) (m0 : PureShimura2.LinearGroup.FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : PureShimura2.LinearGroup.ValuationMatrixBounds) (t1 : PureShimura2.StabilizerFixesCentralizerModLevel)
    (truncWittVars_of_not_dvd : PureShimura2.LinearGroup.SelfCorrespondencePreservesLeafSpace) (eq_zero_of_posDef_conj : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer) (S : PureShimura2.Scheme2) : PairedSubspaceWitnessFromTowerBounds S := bound_of_galois_inputs f1 lv energyBounds minLie c2 m0 zilber_pink_of_orthogonal_to_both t1 truncWittVars_of_not_dvd eq_zero_of_posDef_conj S
theorem assemble_reconstruction_input (ty : PureShimura2.GeometricPointStabilizers.TorusDecompositionFacts) (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (energyBounds : PureShimura2.F.SubvarietyBasicProperties) (minLie : PureShimura2.F.MinimalLieDomainProperties) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (hCombined3 : PureShimura2.LinearGroup.IntegralScalingHeightBound) (m0 : PureShimura2.LinearGroup.FrobeniusNorm)
    (k : PureShimura2.LinearGroup.K) (height_bound_of_offdiag : PureShimura2.LinearGroup.MinimalLieDomainGaloisTransport) (productCompatibility_holds : PureShimura2.LinearGroup.ProductCompatibility3) (pc : PureShimura2.LinearGroup.hasSizeBound) (sp : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization) (t1 : PureShimura2.LinearGroup.HeightSizeComparisons) (zilber_pink_of_orthogonal_to_both : PureShimura2.LinearGroup.ValuationMatrixBounds) (S : PureShimura2.Scheme2) :
    PeriodWitnessBoundFromFactorizations S := reduce2 ty lv overflow_le_bucket_capacity energyBounds minLie map_arithmeticAction2 hCombined3 m0 k height_bound_of_offdiag productCompatibility_holds pc sp t1 zilber_pink_of_orthogonal_to_both S
end PureShimuraBounds2.EffectiveStabilizerBounds
