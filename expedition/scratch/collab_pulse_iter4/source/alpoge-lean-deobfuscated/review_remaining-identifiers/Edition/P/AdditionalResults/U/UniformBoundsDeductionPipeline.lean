/- Reading edition
Formulates specialization, Zariski-density, irreducible-decomposition, and
Q̄-specialization steps, and combines them to deduce the full quantitative uniform-bound
packages over both Q̄ and general algebraically closed characteristic-zero fields.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.U.UniformGeneralTypePointBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext Set
def GeneralTypeBasisSpecialization : Prop := PrimeDefects fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), FinitelyGeneratedExtension k L →
  IsTranscendenceBasis k t → IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType2 (adjoin k (range s)) S → GeneralType2 Ω L
def BasisSpecializationStep : Prop := adaptedBasisProperties → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → FieldExtensionTransfer → GeneralTypeBasisSpecialization
def SpecialFiberFromBasisSpec : Prop := GeneralTypeStableUnderBaseChange → GeneralTypeBasisSpecialization → GeneralTypeFromSpecialFiber
def ForAllAlgClosedCharZero (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def GeneralTypeOpenSpecialization : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ defectIdeal k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (compositeMap : ν → L'), s ∉ defectIdeal k c' → defectIdeal k (Sum.elim c ξ) ≤ defectIdeal k (Sum.elim (algebraMap _ L' ∘ c') compositeMap) →
    (∀ x : ν → k, defectIdeal k (Sum.elim c ξ) ≤ defectIdeal k (Sum.elim c' x) → defectIdeal k compositeMap ≤ defectIdeal k x) → GeneralType2 k (adjoin k (range (compositeMap ∘ e))) →
    GeneralType2 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def ZariskiDenseNoGeneralType : Prop := PrimeDefects fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → HasPointsOnFGSubalgebras ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ defectIdeal F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ defectIdeal F ξ ≤ defectIdeal F x ∧ P ∉ defectIdeal F x) → ∀ W : IntermediateField F L, GeneralType2 F W → W = ⊥
def UniformHypersurfaceStep : Prop := GeneralTypeStableUnderBaseChange → ZariskiDenseNoGeneralType → GeneralTypeOpenSpecialization → GeneralPosition2.Uniform3
def UniformIrredComponents : Prop := ForAllAlgClosedCharZero fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Coordinates4.Irred2 X Z ∧ GeneralPosition2.CutOutInWeight2 B Z
def UniformCoveringStep : Prop := UniformIrredComponents → GeneralPosition2.Uniform3 → GeneralPosition2.PeriodRepresentation
def CountOfPeriodRepresentation : Prop := GeneralPosition2.PeriodRepresentation → GeneralPosition2.Count2
def SpecializeUniformBoundsToQBar : Prop := (GeneralPosition2.Uniform3 → Uniform3) ∧ (GeneralPosition2.PeriodRepresentation → PeriodRepresentation) ∧ (GeneralPosition2.Count2 → Count2)
def GeneralBaseTargetStep : Prop := DualDerivationsAndJacobianChange → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → BaseChangeProperties2 → GeneralTypeHasCertificate → CertificateBoundsSubFamily → GeneralTypeOpenSpecialization → UniformIrredComponents → GeneralPosition2.GeneralTypeConstructible
theorem uniform_lang_and_count_bounds (g : HighFiberPowerGeneralType ∧ GeneralTypeTower) (hAdaptedBasisProps : adaptedBasisProperties) (sub : GeneralTypeStableUnderBaseChange) (down2 : GeneralTypeDescends) (l : FieldExtensionTransfer) (generalType_of_specialization : BasisSpecializationStep) (subspaceTop : SpecialFiberFromBasisSpec) (weightedColumnBlocks : GeneralTypeBasisSpecialization → GeneralTypeOpenSpecialization) (exists_linear_descent_of_rank_le : ZariskiDenseNoGeneralType) (exists_ultrafilter : UniformHypersurfaceStep)
    (comp : UniformIrredComponents) (cast_val_of_dvd : UniformCoveringStep) (left_independent_input_proof : CountOfPeriodRepresentation) (q : SpecializeUniformBoundsToQBar) (hyp : DiscriminantHeightAssembly) (generalType : GT.HyperellipticGeneralTypeCriterion) : Quantitative2 ∧ GeneralPosition2.Quantitative2 :=
  have k := generalType_of_specialization hAdaptedBasisProps sub down2 l
  have u := exists_ultrafilter sub exists_linear_descent_of_rank_le (weightedColumnBlocks k)
  have c := cast_val_of_dvd comp u
  ⟨⟨⟨g.1, g.2, subspaceTop sub k⟩, q.1 u, q.2.1 c, q.2.2 (left_independent_input_proof c), hyp generalType sub (q.2.2 (left_independent_input_proof c))⟩, u, c, left_independent_input_proof c⟩
end UniformBounds2
