/- Reading edition
Defines the extension equations and lifted coordinate families, then formulates
regularity, size, independence and transcendence basis conditions for constructing an
extended chart.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Arithmetic.C.CombinedSystemsAndFieldModelCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap
open Fintype (card)

open Classical in
def extensionEquations (X : GaussianRayAgreement) {τ : Type} (S : SumProductState (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def freeCoordinates2 (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def extendedParameters (X : GaussianRayAgreement) {τ : Type} (S : SumProductState (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def liftedFreeParameters {σ τ : Type} (S : SumProductState σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def combinedPoint2 (X : GaussianRayAgreement) {τ : Type} (S : SumProductState (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def combinedLiftedCoordinates (X : GaussianRayAgreement) {τ : Type} (S : SumProductState (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (liftedFreeParameters S x') (combinedPoint2 X S x')

def SpecializedExtensionRegularity : Prop := ∀ (X : GaussianRayAgreement) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : SumProductState (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.FieldInequalityAt c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    IsRegularSystemAt (freeCoordinates2 X S a) (fun i => subst (X.z.val ∘ X.y) (extensionEquations X S a i)) (Sum.elim c ω)

def PointDomainGeneratesField : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ), X.Size2 g → Subfield.closure (X.z.A : Set X.K) = ⊤

def LiftedCoordinateSizeBounds : Prop := Field.JacobianStatement → ∀ (G : ℕ → ℕ), Size2.Unramified2 G → ∀ (X : GaussianRayAgreement) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : SumProductState (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : RationalPoint2 K' ℚ), X.s + card τ ≤ 2 * g → S.Size2 g →
  S.FieldInequalityAt c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ freeCoordinates2 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extensionEquations X S a i) = 0) →
    (∀ j, AlgOfSize2 (G (3 * g)) (liftedFreeParameters S x') (x' (.inl j))) ∧ ∀ l, AlgOfSize2 (G (3 * g)) (combinedLiftedCoordinates X S x') (x' l)

def CombinedLiftedIndependence : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (τ : Type) [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.Size2 g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ freeCoordinates2 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extensionEquations X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : freeCoordinates2 X S a => x' t) → AlgebraicIndependent ℚ (combinedLiftedCoordinates X S x')

def ParametersAlgebraicOverSelected : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ), X.Size2 g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def DerivationVanishingOnGenerators : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def AlgOfSizeMapExtend : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    AlgOfSize2 g y x → AlgOfSize2 g' y' (φ x)

def LiftedTranscendenceBasis : Prop := Field.DerivationFrame.TranscendenceBasisOverParameters → CombinedLiftedIndependence → ParametersAlgebraicOverSelected →
  AlgOfSizeMapExtend → ∀ (X : GaussianRayAgreement) (g e : ℕ) (τ : Type) [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.Size2 g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ freeCoordinates2 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extensionEquations X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : freeCoordinates2 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, AlgOfSize2 e (liftedFreeParameters S x') (x' (.inl j))) → (∀ l, AlgOfSize2 e (combinedLiftedCoordinates X S x') (x' l)) →
    IsTranscendenceBasis (gen (extendedParameters X S x')) (combinedPoint2 X S x')

def LiftedChartOfBasisAndDuals : Prop := DualDerivationsExist → CombinedLiftedIndependence → DerivationVanishingOnGenerators → AlgOfSizeMapExtend → ∀ (X : GaussianRayAgreement)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : SumProductState (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : RationalPoint2 K' ℚ), X.Size2 g →
  card τ ≤ g → S.Size2 g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  InvMemOfValNeZero z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ freeCoordinates2 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (extensionEquations X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : freeCoordinates2 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, AlgOfSize2 e (combinedLiftedCoordinates X S x') (x' l)) → IsTranscendenceBasis (gen (extendedParameters X S x')) (combinedPoint2 X S x') →
    ∃ (X' : GaussianRayAgreement) (ε : GaussianRayAgreement.Extension3 X X'), ε.RealizesRationalValues ω ∧ X'.Size2 e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.CoordinateHeightBound h J → (∀ t, ht (ω t) ≤ h * J) → X'.CoordinateHeightBound h J) ∧
      ∀ e' r, X'.ExceptionalOrSmallAuxPolynomial e' r → Exceptional2 e' (S.restrictedCoordinates c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        HasBoundedRelation e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
