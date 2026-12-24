/- Reading edition
Wires previously proved auxiliary results into the framework record, deriving each named
input such as computability, kernel lifting, transfer, certificates, inertia finiteness,
and the final assembly from earlier hypotheses.
-/

import P.Siegel.T.ThetaPeriodicityAndCongruenceTransfer
import P.Siegel.G.GaloisLiftingToSingleLieDomainTranslates
import P.Siegel.A.AuxiliaryResultAssembly

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

theorem theta_translation_level_mono2 : GramDeterminantBounds → ThetaTranslationAndLevelMonotonicity := fun _ => theta_translation_and_level_mono
theorem arithmetic_computability2 : GramDeterminantBounds → GaloisSymplecticActionTransport → GaloisInverseAndCommutantTransport → ArithmeticComputability := coe_coeff_ne_zero
theorem point_morphisms2 : ThetaTranslationAndLevelMonotonicity → ConjugateExistenceAtEveryLevel → ArithmeticComputability → PointMorphisms := pre_finiteness_statement_holds
theorem integral_kernel_lifting_holds : IntegralKernelLifting := integral_kernel_lifting2
theorem field_embedding_transfer6 : hCoordBounds → IntegralKernelLifting → FieldEmbeddingTransfer := fun _ => finiteness_branch_of_auxiliary_results
theorem diagonal_absolute_value_estimates4 : GramDeterminantBounds → LieDomainTransportByIsomorphism → LocalFinitenessAndTranslateLifting → SecondAuxIndex → GaloisCompositionAndLevelFourAction → ThetaTranslationAndLevelMonotonicity → LieDomainAlgebraicityAndIrreducibility → PointMorphisms → F.HasPairedFlagTransfer → DiagonalAbsoluteValueEstimates := slotLabels
theorem valuative_certificate4 : GramDeterminantBounds → hCoordBounds → LocalUniformization → SpecialLieStructure → MinimalLieDomainProperties → ArithmeticComputability → hTwoLeC → IntegralKernelLifting → FieldEmbeddingTransfer → ValuativeCertificate := fun _ _ _ => widthFactor
theorem leaf_pullback_axiom2 : GramDeterminantBounds → SubvarietyBasicProperties → MinimalLieDomainProperties → GeneralPositionDensity → SecondAuxIndex → GaloisCompositionAndLevelFourAction → DefiningMatrixHeightBound → LieDomainAlgebraicityAndIrreducibility → PointMorphisms → DiagonalAbsoluteValueEstimates → ValuativeCertificate → F.HasPairedFlagTransfer → growthStatement :=
  fun a b c d e f _ => hPowerLower2 a b c d e f
theorem supporting_conditions3 : GramDeterminantBounds → SubvarietyBasicProperties → MinimalLieDomainProperties → LieDomainTransportByIsomorphism → LocalFinitenessAndTranslateLifting → SecondAuxIndex → LieDomainAlgebraicityAndIrreducibility → ArithmeticComputability → PointMorphisms → FieldEmbeddingTransfer → DiagonalAbsoluteValueEstimates → growthStatement → F.HasPairedFlagTransfer → ConjugateSubvarietyExistence :=
  fun a b c d e _ => hLowerBound6 a b c d e
theorem eventual_form_representation5 : GramDeterminantBounds → SubvarietyBasicProperties → MinimalLieDomainProperties → LieDomainTransportByIsomorphism → LocalFinitenessAndTranslateLifting → ArithmeticComputability → hTwoLeC → FieldEmbeddingTransfer → growthStatement → ConjugateSubvarietyRigidity := hC8Le
theorem inertia_finiteness4 : hCoordBounds → LocalUniformization → GaloisInverseAndCommutantTransport → ArithmeticComputability → IntegralKernelLifting → InertiaFiniteness := fun _ _ => inertia_of_inputs
theorem final_assembly5 : FrobeniusGradingExists → PrimeFiltrationFamily → LocalUniformization → SubvarietyBasicProperties → MinimalLieDomainProperties → BlockLieProducts → SpecialPointCountabilityAndDensity → SpecialPointsCountableRigid → ArithmeticComputability → FieldEmbeddingTransfer → ConjugateSubvarietyExistence → ConjugateSubvarietyRigidity → InertiaFiniteness → GaloisTransportOfLieDomains := conj
theorem all (o : AuxiliaryImplications) : AuxiliaryImplications :=
  { o with theta_translation_level_mono2 := theta_translation_level_mono2, arithmetic_computability2 := arithmetic_computability2, point_morphisms2 := point_morphisms2, integral_kernel_lifting_holds := integral_kernel_lifting_holds, field_embedding_transfer6 := field_embedding_transfer6, diagonal_absolute_value_estimates4 := diagonal_absolute_value_estimates4, valuative_certificate4 := valuative_certificate4, leaf_pullback_axiom2 := leaf_pullback_axiom2,
           supporting_conditions3 := supporting_conditions3, eventual_form_representation5 := eventual_form_representation5, inertia_finiteness4 := inertia_finiteness4, final_assembly5 := final_assembly5 }

end CongruenceAndGaloisLifting
end Siegel2
