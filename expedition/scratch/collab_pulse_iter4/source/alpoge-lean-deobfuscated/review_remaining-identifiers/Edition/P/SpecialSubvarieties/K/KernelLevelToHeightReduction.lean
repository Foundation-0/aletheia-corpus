/- Reading edition
Combines height, residue subspace, coordinate, and Galois transport hypotheses to derive a
conditional bound and reduce Zilber–Pink to uniform kernel level bounds.
-/

import P.SpecialSubvarieties.S.SchemeExistenceAndZilberPinkConclusion
import P.PureShimura.F.FinitenessEstimateStatements

set_option autoImplicit false
namespace ZilberPinkReduction
open PureShimura2

def HeightBoundFromKernelLevel : Prop := ∀ S, uniformKernelLevelBound S → uniformHeightOrSubspace S
def HeightSizeComparisons : Prop := ∀ _ : ∀ S, uniformKernelLevelBound S, ZilberPink2
theorem hPowAux4 (ht : H.FinalTheoremReduction) (sz : ∀ S, H.ThetaRatioHeightBound S) (radius2 : H.SchemeConclusionFromPrimeFamilies) (overflow_le_bucket_capacity : F.SpecialLieStructure) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (cls : H.SchemeClassFromZeroBound) (s1 : H.ResidueSubspaceFamily true)
    (s2 : H.ResidueSubspaceFamily false) (isActiveSlot : H.CellCommutationForAllSchemes) (powAct : GaloisTransportOfLieDomains) (commutatorPreimage_eq : StabilizerFixesCentralizerModLevel) (scaleChain : ∀ S, H.uniformCoordinateSystemBound S) : HeightBoundFromKernelLevel :=
  FinitenessEstimates.hFourLe4 ht sz radius2 overflow_le_bucket_capacity x_of_ground_relation_and_m cls s1 s2 isActiveSlot powAct commutatorPreimage_eq scaleChain
theorem zilber_pink_main (g : ZilberPinkOfUniformBounds) (s : ThetaFamiliesExistForAllData) (h : HeightBoundFromKernelLevel) : HeightSizeComparisons := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end ZilberPinkReduction
