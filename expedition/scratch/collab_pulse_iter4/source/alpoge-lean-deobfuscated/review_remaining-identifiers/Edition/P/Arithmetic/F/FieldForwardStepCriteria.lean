/- Reading edition
Defines the tangent, specialization, algebraic dependence and height estimates needed to
assemble the forward step for a field model.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open StatementData NumberField Height MvPolynomial Module
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

def TangentUniqueness : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), IsTangentData ρ x v → IsTangentData ρ x v' → v = v'

def JacobianNonvanishingLift : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), Specialises2 x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def ExceptionalOfDependentLift : Prop := ∀ G : ℕ → ℕ, Good G → Size2.BoxEstimates G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : SumProductState σ) (X : DerivationFrame) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), Sized2 (G g) X (S.restrictedCoordinates c' (x' ∘ .inl)) c' x' →
  Specialises2 (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → Exceptional2 (G^[10] g) (x ∘ .inl)

def ExceptionalOrSpecializationPoint : Prop := ∀ G : ℕ → ℕ, Good G → Size2.BoxEstimates G → finiteFamilyBounds G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : SumProductState σ) (X : DerivationFrame) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), Sized2 (G g) X (S.restrictedCoordinates c' (x' ∘ .inl)) c' x' → IsAdmissible8 (G^[30] g) (S.restrictedCoordinates c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), Specialises2 (Sum.elim c' x') (Sum.elim c x) →
    Exceptional2 (G^[60] g) (S.restrictedCoordinates c (x ∘ .inl)) ∨ ∃ z : RationalPoint2 X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def BoundedTangentAndLogMinors : Prop := ∀ G : ℕ → ℕ, Good G → Size2.BoxEstimates G → TangentUniquenessAndQuotientBounds G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : SumProductState σ)
  (X : DerivationFrame) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
  Sized2 (G g) X (S.restrictedCoordinates c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, IsTangentData ρ x' v' ∧ (∀ s l, AlgOfSize2 (G^[5] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, AlgOfSize2 (G^[5] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (tangentLogMinor x' v' I)

def TangentSpecializationOfUniqueness : Prop := TangentUniqueness → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : RationalPoint2 K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsTangentData ρ x' v' → IsTangentData ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def TangentMinorRealization : Prop := TangentUniqueness → CharZeroFieldReduction → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  IsTangentData ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (shiftDerivation : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (logJacobianDet shiftDerivation (x₀ ∘ I ∘ e)) = tangentLogMinor x' v' I

def HeightRelationOfTangentBounds : Prop := ∀ G : ℕ → ℕ, Good G → Size2.BoxEstimates G → ChartMergeStatement G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : SumProductState σ) (X : DerivationFrame)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (embed15 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (shiftDerivation : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (embed15 i))) → Sized2 (G g) X (S.restrictedCoordinates c' (x' ∘ .inl)) c' x' →
    (∀ s l, AlgOfSize2 (G^[5] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, AlgOfSize2 (G^[5] g) (S.restrictedCoordinates c' (x' ∘ .inl)) (tangentLogMinor x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (logJacobianDet shiftDerivation (x₀ ∘ I ∘ e)) = tangentLogMinor x' v' I) →
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G^[30] g) (S.restrictedCoordinates c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : RationalPoint2 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → IsExceptionalPoint g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          HasBoundedRelation (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def ForwardStepAssembly2 : Prop := TangentUniqueness → JacobianNonvanishingLift → ExceptionalOfDependentLift → ExceptionalOrSpecializationPoint → BoundedTangentAndLogMinors → TangentSpecializationOfUniqueness →
  TangentMinorRealization → HeightRelationOfTangentBounds → FieldReductionOfFrameEstimates

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
