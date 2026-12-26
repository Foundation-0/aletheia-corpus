/- Reading edition
Defines size conditions and reduction statements connecting regular systems, derivation
frames, logarithmic Jacobians, specialisation heights and bounded polynomial relations.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelectionPart2
public import P.Vojta.D.DifferentialModelAssemblyPart2
public import P.Vojta.P.PolynomialRelationsAndTowerHeightsPart2
public import P.Vojta.L.LogJacobianSpecializationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Derivations2
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

structure Sized2 (g : ℕ) (X : DerivationFrame) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize2 g y (c j)) ∧ (∀ l, AlgOfSize2 g y (w l)) ∧ ∀ i, AlgOfSize2 g y (X.T i)

def IsAdmissible8 (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, AlgOfSize2 g y x

variable (G : ℕ → ℕ)

def charZeroPolynomialStatement : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), IsRegularSystemAt T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises2 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def JacobianStatement : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises2 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → IsRegularSystemAt T ρ x → IsRegularSystemAt T ρ w

def FieldGenusBound : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : SumProductState σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.Size2 g → IsTangentData ρ x v → S.FieldInequalityAt c (x ∘ .inl) →
    ∃ (X : DerivationFrame) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized2 (G g) X (S.combineCoords c' (x' ∘ .inl)) c' x' ∧ Specialises2 (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def CharZeroFieldReduction : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ shiftDerivation : Basis σ K (Derivation ℚ K K), IsTangentData ρ x fun s l => shiftDerivation s (x l)

def finiteFamilyBounds : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.StructuralData g w →
  gen w = ⊤ → IsAdmissible8 g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, Bounded2 (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises2 w w' → aeval w' h ≠ 0 →
      ∃ z : RationalPoint2 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def finiteSetHeightStatement : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.StructuralData g w → IsAdmissible8 g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, IsAdmissible8 (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def parameterComplexityStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), Sized2 g X y c w → (∀ j, AlgOfSize2 g y (D (c j))) →
  (∀ i, AlgOfSize2 g y (D (X.T i))) → ∀ x, AlgOfSize2 g y x → AlgOfSize2 (G g) y (D x)

def ChartDescentStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), AlgOfSize2 (G g) y ϑ ∧ UnivariateCoefficientBound (G g) W ∧ W.Monic ∧
      evalCoeffPoly c X.T ϑ W = 0 ∧ evalCoeffPoly c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ IsMinimalForEvaluation c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, AlgOfSize2 g' y x → ∃ q a, Bounded2 (G g') q ∧ UnivariateCoefficientBound (G g') a ∧ evaluationHom2 c X.T q ≠ 0 ∧
        evaluationHom2 c X.T q * x = evalCoeffPoly c X.T ϑ a

def parameterBoundsStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, AlgOfSize2 g y (η i) ∧ AlgOfSize2 g y (η' i)) → logJacobianDet X.D η ≠ 0 → logJacobianDet X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded2 (G g) P ∧
      evaluationHom2 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      logJacobianDet X.D η' * η' i₀ * evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(logJacobianDet X.D η * η i₀ * evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def ChartBoundStatement : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, logJacobianDet X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ logJacobianDet X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, logJacobianDet X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def EffectiveParameterBound : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize2 g y (ξ β i)) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ImportedModel γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      ImportedModelSize (G g) 𝓜 ∧ AlgOfSize2 (G g) y ϑ ∧ (∀ f, AlgOfSize2 (G g) y (v f)) ∧
      ModelRelationsHold 𝓜 (differenceChartEquations c) ∧ HasCoordinateWitnesses 𝓜 (differenceChartEquations c) ∧
      evaluationHom2 c X.T 𝓜.dl ≠ 0 ∧ evalCoeffPoly c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, evaluationHom2 c X.T 𝓜.dl * v f = evalCoeffPoly c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.twistedBlock β') * logJacobianDet X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def ChartTransferStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized2 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize2 g y (ξ β i)) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasBoundedRelation (G g₁) (r * J) fun i => z.val (X.T i)

def generatedFieldBound : Prop := ∀ (X : DerivationFrame) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, LogJacobianBounds.PreservesBaseField X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (LogJacobianBounds.logJacobian2 shiftDerivation u)

def LabelHeightStatement : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.StructuralData g c → E.StructuralData g y → AlgOfSize2 g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, IsAdmissible8 (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : RationalPoint2 E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def ChartLiftStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized2 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize2 g y (ι (u a i))) → (∀ a, logJacobianDet shiftDerivation (u a) ≠ 0 ∧ AlgOfSize2 g y (ι (logJacobianDet shiftDerivation (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), IsAdmissible8 (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : RationalPoint2 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (logJacobianDet X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a)))) ≤ G g * m * w (z.val (logJacobianDet X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a)))) ≤ m * w (z.val (logJacobianDet X.D (ι ∘ u a ∘ e))))

def ChartMergeStatement : Prop := ∀ (g : ℕ) (X : DerivationFrame) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized2 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize2 g y (ι (u a i))) → (∀ a, logJacobianDet shiftDerivation (u a) ≠ 0 ∧ AlgOfSize2 g y (ι (logJacobianDet shiftDerivation (u a)))) →
    ∃ 𝒢 : Finset X.K, IsAdmissible8 (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : RationalPoint2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          placeLogSum (fun β => z.val (ι (logJacobianDet shiftDerivation (u β)))) (fun β i => z.val (ι (u β i))) a b →
          HasBoundedRelation (G g) (r * J) fun i => z.val (X.T i)

def SumProductLiftingStatement : Prop := DualDerivationsExist → charZeroPolynomialStatement → JacobianStatement → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  FieldGenusBound G'
def TangentBasisOfDualDerivations : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → CharZeroFieldReduction
def BoundedQuotientSpecialization : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → finiteFamilyBounds G'
def SpecialisedHeightBoundOfLift : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → QuotientHeightBound G → finiteSetHeightStatement G'
def DerivationSizeTransferStatement : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → parameterComplexityStatement G'
def BoundedMonicRelationStatement : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → ChartDescentStatement G'
def LogJacobianComparisonStatement : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → parameterBoundsStatement G'
def ExchangeTreeOfColumnExchange : Prop := NonsingularColumnExchange → ChartBoundStatement
def FieldModelConstructionStatement : Prop := IndependentRelationsSpecialize → FrameRelationsSpecialize → FrameIdentitiesSpecialize → ChartBoundStatement →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → parameterComplexityStatement G → ChartDescentStatement G → parameterBoundsStatement G → EffectiveParameterBound G'
def FrameRelationOfImportedModel : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → EffectiveParameterBound G → ImportedModelRelationBound G → ChartTransferStatement G'
def BasisExtensionOfDualDerivations : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → generatedFieldBound
def IntegralLabelHeightStatement : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → LabelHeightStatement G'
def JacobianComparisonOfIntegralBound : Prop := generatedFieldBound → LogJacobianBounds.LogJacobianRatioIntegrality → LogJacobianBounds.NonzeroLogJacobianMinor → LogJacobianBounds.DerivationBasisExtensionality →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → parameterComplexityStatement G → LabelHeightStatement G → ChartLiftStatement G'
def EmbeddedRelationOfFrameRelation : Prop := SmallHeight.numberFieldTransferStatement → ∀ G G', Lift G G' → Size2.BoxEstimates G → finiteSetHeightStatement G →
  ChartLiftStatement G → ChartTransferStatement G → ChartMergeStatement G'
def FieldReductionOfFrameEstimates : Prop := CharZeroFieldReduction → ∀ G G', Lift G G' → Size2.BoxEstimates G → TangentUniquenessAndQuotientBounds G → FieldGenusBound G →
  finiteFamilyBounds G → ChartMergeStatement G → RegularStateDescentAlternatives G'

end ArithmeticCore.V.Vojta.Field
