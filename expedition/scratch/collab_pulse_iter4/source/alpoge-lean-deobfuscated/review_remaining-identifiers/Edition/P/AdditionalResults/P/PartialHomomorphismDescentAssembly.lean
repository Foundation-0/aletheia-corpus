/- Reading edition
Defines a reduction from bounded specialization ratios, field embeddings and uniqueness to
descent, then combines this reduction with height and hyperbolicity inputs.
-/

import P.AdditionalResults.C.CurveHeightAndSpecializationInputs
import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms
open IntermediateField ArithmeticBackground UniformBounds2 GT Set
def RationalDegreeBoundFromIndexWeights : Prop := ForAllFieldExtensions fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ indexWeight F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def IsQuotientOfElements {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def GeneralTypeBoundedQuotients : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => FinitelyGeneratedExtension k Ω → GeneralType2 Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, CoordinateFamily Ω G p → ∀ y ∈ Y, IsQuotientOfElements U (p y)
def DescentFromBoundedQuotients : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, CoordinateFamily Ω G (p G) ∧ ∀ y ∈ Y, IsQuotientOfElements U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), FinitelyGeneratedExtension k T ∧ GridBoundary Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def GeneralTypeGridBoundaryUniqueness : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → FinitelyGeneratedExtension k Ω → GeneralType2 Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  GridBoundary Ω K.val → GridBoundary Ω K'.val → K = K'
def GeneralTypeDescentReduction : Prop := BaseChangeProperties2 → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → GeneralTypeSubfieldsDescend → GeneralTypeBoundedQuotients → DescentFromBoundedQuotients → GeneralTypeGridBoundaryUniqueness → GeneralTypeSpecializationDescent
theorem quantitative_of_inputs (hDualDerivations : DualDerivationsAndJacobianChange) (sub : GeneralTypeStableUnderBaseChange) (hBaseChange : BaseChangeProperties2) (down2 : GeneralTypeDescends) (weightedColumnBlocks : GeneralTypeOpenSpecialization) (galoisCompat2 : GeneralTypeSubfieldsDescend) (degreeBound29 : AlgebraicSpecializationDegreeBound) (vj : LogFormSpecializationHeightBound) (hy : LogGeneralTypeHeightBound) (hFullIndexEquiv : FullIndexGeneralTypeEquivalence) (gen : RatIndicatorGenusFormula) (integralityBound : GeneralTypeBoundedQuotients) (formulaClosure : DescentFromBoundedQuotients) (jetReconstruction : GeneralTypeGridBoundaryUniqueness)
    (a : HeightBoundReductions) (u : HyperbolicityFromHeightBounds) (c : HypersurfaceBoundFromLogForms) (b : GeneralTypeDescentReduction) : Quantitative2 :=
  ⟨(a degreeBound29).1 vj, (a degreeBound29).2 hy, u sub weightedColumnBlocks hFullIndexEquiv hy, c hDualDerivations ((a degreeBound29).1 vj), b hBaseChange sub down2 galoisCompat2 integralityBound formulaClosure jetReconstruction, gen, fun Ω R ι _ _ _ _ _ _ x => hFullIndexEquiv Ω R ι x⟩
end PartialHomomorphisms
