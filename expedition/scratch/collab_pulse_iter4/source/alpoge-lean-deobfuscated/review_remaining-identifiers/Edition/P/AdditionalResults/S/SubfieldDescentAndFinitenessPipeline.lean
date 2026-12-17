/- Reading edition
Formulates descent, bounded generation, and automorphism finiteness steps for general-type
subfields and assembles them to prove finiteness of general-type intermediate fields and
algebra embeddings over algebraically closed characteristic-zero fields.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.G.GeneralTypeSubfieldFiniteness

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set
open Coordinates4 (Qbar)
def TaggedElementsDescend : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => FinitenessOverClosure k K → GridBoundary F j → ∀ (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (z : σ → K) D (x : ι → K) m c g, FinitelyGeneratedExtension k K →
  TranscendenceBasisWithDualDerivations (k := F) (j ∘ z) D → TaggedIndex D m (fun O => ht (j ∘ x) O ^ c) g → g ∈ span F (range j)
def gaussLemmaStatement : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => FinitelyGeneratedExtension k K → FinitelyGeneratedExtension k F → FinitenessOverClosure k K → GridBoundary F j → ∀ (τ σ : Type) [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
  (valSubring3 : ValuationSubring F) (u : τ → F) i (z : σ → K), IsValuationAdaptedBasis k valSubring3 u i → IsValuationUniformizer valSubring3 (u i) → IsTranscendenceBasis k z → ∃ O : ValuationSubring L, O.comap (algebraMap F L) = valSubring3 ∧
    IsValuationAdaptedBasis k O (Sum.elim (algebraMap F L ∘ u) (j ∘ z)) (.inl i) ∧ IsValuationUniformizer O (algebraMap F L (u i)) ∧
    ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = maxValuation2 O (algebraMap F L ∘ a)
def GeneralTypeSubfieldDescentFG : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitelyGeneratedExtension k F → FinitenessOverClosure k F → FinitelyGeneratedExtension k K → FinitenessOverClosure k K → GridBoundary F j →
  ∀ W : IntermediateField F L, GeneralType2 F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def SubfieldDescentFGStep : Prop := DualDerivationsAndJacobianChange → jacobianBoundOrAdaptedBasis → localJacobianBoundProperties → BoundedSeminormKernelGenerators → BaseChangeProperties2 → GenericCompositumExists → TaggedSpanBound → TaggedElementsDescend → gaussLemmaStatement → ExistsGrowthProductSection → GeneralTypeSubfieldDescentFG
def GeneralTypeSubfieldsDescend : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → FinitelyGeneratedExtension k K → GridBoundary F j → ∀ W : IntermediateField F L, GeneralType2 F W → ∃ C : IntermediateField k K, W = adjoin F (j '' C)
def SubfieldDescentAlgClosedStep : Prop := BaseChangeProperties2 → GeneralTypeDescends → GeneralTypeSubfieldDescentFG → GeneralTypeSubfieldsDescend
def GeneralTypeSubfieldsUniformlyGenerated : Prop := ForAllFieldExtensions fun k K _ _ _ => IsAlgClosed k → FinitelyGeneratedExtension k K → ∃ V : Submodule k K, V.FG ∧ ∀ W : IntermediateField k K, GeneralType2 k W →
  ∃ E ≤ V, W = adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}
def GeneralTypeSubfieldBoundStep : Prop := DualDerivationsAndJacobianChange → TaggedSpanBound → GeneralPosition2.Bounded2 → GeneralTypeSubfieldsUniformlyGenerated
def GeneralTypeSubfieldFinitenessStep : Prop := GeneralTypeStableUnderBaseChange → BaseChangeProperties2 → GeneralTypeOpenSpecialization → GeneralTypeSubfieldsUniformlyGenerated → GeneralTypeSubfieldsDescend → RegularSubfieldCount
def GeneralTypeAutFinite : Prop := ForAllFieldExtensions fun k W _ _ _ => IsAlgClosed k → GeneralType2 k W → Finite (W ≃ₐ[k] W)
def GeneralTypeAutFiniteStep : Prop := DualDerivationsAndJacobianChange → GeneralTypeStableUnderBaseChange → BaseChangeProperties2 → derivationMatrixRigidity → DerivationSpaceProperties → GeneralTypeAutFinite
def GeneralTypeHomFiniteStep : Prop := GeneralTypeStableUnderBaseChange → RegularSubfieldCount → GeneralTypeAutFinite → FiniteGeneralTypeEmbeddings
theorem finiteDimensional_of_fg_isAlgebraic (hDualDerivations : DualDerivationsAndJacobianChange) (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (hOrderBound9 : localJacobianBoundProperties) (rel : BoundedSeminormKernelGenerators) (sub : GeneralTypeStableUnderBaseChange) (hBaseChange : BaseChangeProperties2) (pow : GenericCompositumExists) (fin : TaggedSpanBound) (down2 : GeneralTypeDescends) (vec : derivationMatrixRigidity) (commutator3 : ExistsGrowthProductSection) (weightedColumnBlocks : GeneralTypeOpenSpecialization) (derivation_space_properties_proof : DerivationSpaceProperties) (b : GeneralPosition2.Bounded2)
    (den : TaggedElementsDescend) (gauss_norm_mul : gaussLemmaStatement) (hLowerPos : SubfieldDescentFGStep) (r : SubfieldDescentAlgClosedStep) (ringClosure : GeneralTypeSubfieldBoundStep) (fg_field_bound_holds : GeneralTypeSubfieldFinitenessStep) (finite_automorphisms_statement : GeneralTypeAutFiniteStep) (map : GeneralTypeHomFiniteStep) : RegularSubfieldCount ∧ FiniteGeneralTypeEmbeddings :=
  have s := fg_field_bound_holds sub hBaseChange weightedColumnBlocks (ringClosure hDualDerivations fin b) (r hBaseChange down2 (hLowerPos hDualDerivations hJacobianOrBasis hOrderBound9 rel hBaseChange pow fin den gauss_norm_mul commutator3))
  ⟨s, map sub s (finite_automorphisms_statement hDualDerivations sub hBaseChange vec derivation_space_properties_proof)⟩
end UniformBounds2
