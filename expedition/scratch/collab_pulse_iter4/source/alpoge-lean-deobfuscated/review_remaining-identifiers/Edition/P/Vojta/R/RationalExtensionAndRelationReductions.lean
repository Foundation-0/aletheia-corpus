/- Reading edition
Defines regular system lifting and elimination, rational pair extension and descent, and
reductions transferring bounded kernel vectors to coordinate relations and specialized
relations.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def RegularSystemExtension : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : RationalPoint2 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → IsRegularSystemAt T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : RationalPoint2 K' F), InvMemOfValNeZero z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧ (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def RegularSystemDerivativeElimination : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), IsRegularSystemAt T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) → aeval (fun t : T => x t) μ = 0 →
    ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤ μ.totalDegree ∧
      IsRegularSystemAt (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def RationalPairAbove (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : SumProductState (Fin X.s ⊕ τ)) (c : S.γ → ℚ) : Prop :=
  S.FieldInequalityAt c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def IndependentExtensionExists : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : SumProductState (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.Size2 g → card τ ≤ g → S.Size2 g → RationalPairAbove X ω S c →
    ∃ (X' : GaussianRayAgreement) (ε : GaussianRayAgreement.Extension3 X X'), ε.RealizesRationalValues ω ∧ X'.Size2 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.CoordinateHeightBound h J → (∀ t, ht (ω t) ≤ h * J) → X'.CoordinateHeightBound h J) ∧
      ∀ e r, X'.ExceptionalOrSmallAuxPolynomial e r → Exceptional2 e (S.restrictedCoordinates c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        HasBoundedRelation e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def SumProductReductionStep : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : SumProductState (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.Size2 g → RationalPairAbove X ω S c →
    (Exceptional2 g (S.restrictedCoordinates c (Sum.elim (X.z.val ∘ X.T) ω)) → X.ExceptionalOrSmallAuxPolynomial g (G g * (1 + ∑ k, ht (c k))) ∨
      ∃ (S' : SumProductState (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G g) ∧ RationalPairAbove X ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (HasBoundedRelation g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.ExceptionalOrSmallAuxPolynomial g r ∨
      ∃ (S' : SumProductState (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G g) ∧ RationalPairAbove X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def RationalPairDescent : Prop := ∀ (X : GaussianRayAgreement) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : SumProductState (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.Size2 g → X.CoordinateHeightBound g J → card τ ≤ g → (∀ t, ht (ω t) ≤ g * J) → S.Size2 g →
  RationalPairAbove X ω S c → g ≤ g' → X.SmallHeight (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.ExceptionalOrSmallAuxPolynomial (G' g) (J / (g' + 1)) ∨ X.HasAdmissibleRationalExtension G ω g (G' g) J ∨
      ∃ (S' : SumProductState (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G' g) ∧ RationalPairAbove X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def SmallKernelVectorBound : Prop := ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
  (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0

def RegularPointHeightBound : Prop := ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), card ι ≤ g → (∀ i, Bounded2 g (ρ i)) →
  IsRegularSystemAt T (fun i => subst p (ρ i)) x →
    ∀ l, HasBoundedRelation (G g) (G g * (1 + ∑ k, ht (p k))) fun o : Option T => o.elim (x l) fun t => x t

def AuxPolynomialForTranscendenceBasis : Prop := ∀ (X : GaussianRayAgreement) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.Admissible4 g (G g) J →
  AlgebraicIndependent X.κ t → (∀ k, AlgOfSize2 g X.y (t k)) → HasBoundedRelation g r (X.z.val ∘ t) →
    HasBoundedRelation (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def ExistsUniversallyAdmissibleSpecialization : Prop := ∃ X : GaussianRayAgreement, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.StronglyAdmissible G g J

def DifferentialExtensionFromLift : Prop := DualDerivationsExist → RegularSystemExtension → Field.JacobianStatement → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  IndependentExtensionExists G'
def SumProductReductionFromElimination : Prop := RegularSystemDerivativeElimination → ∀ G G', Lift G G' → QuotientHeightBound G → SumProductReductionStep G'
def RationalPairDescentOfExtensionAndReduction : Prop := ∀ G G', IteratedLift 1 G G' → IndependentExtensionExists G → SumProductReductionStep G → RationalPairDescent G G'
def RationalExtensionReduction : Prop := ∀ G H G', IteratedLift 1 H G' → RationalPairDescent G H → RationalExtensionExistence G G'
def BoundedKernelVectorOfQuotientHeight : Prop := ∀ G G', Lift G G' → QuotientHeightBound G → SmallKernelVectorBound G'
def RegularPointHeightFromSmallSolutions : Prop := ∀ G G', Lift G G' → SmallKernelVectorBound G → RegularPointHeightBound G'
def AuxPolynomialTransferStep : Prop := LogJacobianBounds.DualDerivationsExist2 → AbcCriteria.Assumptions2.DerivationBasisExpansion → ∀ G G', Lift G G' →
  Size2.BoxEstimates G → PlaceResidueProperties G → RegularPointHeightBound G → AuxPolynomialForTranscendenceBasis G'

end ArithmeticCore.V.Main7.SubstMap
