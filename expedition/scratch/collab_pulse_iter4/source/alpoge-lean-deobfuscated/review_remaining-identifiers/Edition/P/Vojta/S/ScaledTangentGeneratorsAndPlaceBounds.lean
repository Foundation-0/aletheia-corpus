/- Reading edition
Defines conditions for constructing bounded integral tangent generators by specialization
and traces, then using local coordinate estimates to bound sums of logarithmic Jacobian
minors.
-/

import P.Vojta.S.ScaledEmbeddingGeneratorStatements
import P.Arithmetic.D.DerivationAndIntegralRelationStatements
import P.Vojta.G.GermSizeAndExtensionStatements
import P.Vojta.S.SharpDiscriminantHeightCompatibility

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Matrix ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.HeightElimination
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open StatementData (ht)
open Fintype (card)

section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}

def PivotRatioProperty {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def HasBoundedTangentComplement (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    logHouse m ≤ Λ ∧ (∀ w : FinitePlace F, PivotRatioProperty x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, PivotRatioProperty x A (Γ * V) fun t => w t ≤ Real.exp Λ

def TangentRowPlaceBounds {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end

def TangentComplementTrichotomy : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, Bounded2 (size L) (ρ i)) → IsTangentData ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    Small2 X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + endpointCutWeight a 4)
  Exceptional2 (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small2 (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ HasBoundedTangentComplement x V A (2 ^ S * Real.log X)

def HasDeterminantBound : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → HasBoundedTangentComplement x V A Λ → TangentRowPlaceBounds N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, tangentLogMinor x V (a w) ≠ 0) →
    (∀ w, tangentLogMinor x V (b w) ≠ 0) → placeLogSum (tangentLogMinor x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)

section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

def IsGenericScaledPresentation {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.Regular2 (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.coord2 (algebraMap ℚ K ∘ c) t ϑ = ξ

def IsBoundedScaledTangentDirection {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.isScaledTangentDirection ρ c t ϑ z ∧ ∀ I v, 𝒮.logDerivMinor c t ϑ I ≠ 0 →
  (∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) → w (𝒮.logDeriv4 c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
      w (𝒮.logDeriv4 c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ

def HasBoundedTangentGeneratorData (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ hRatePos,
    𝒮.HasIntegralTangentRelations ρ (algebraMap ℚ E ∘ c) n z q t₀ hRatePos ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def SpansAtSomeRegularPoint (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (hRatePos : E), 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ hRatePos ∧
    𝒮.TangentDirectionsSpan (algebraMap ℚ E ∘ c) t₀ hRatePos fun b k => (z b k : E)
end

def IsIntegralWithHouseBound2 {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b

def RationalParameterEvaluationBound : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.weightedSimplex X L (y l)) → Bounded2 (size L) P →
    𝒢.weightedSimplex X (L + endpointCutWeight a 2) (evaluationHom2 (algebraMap ℚ 𝒢.K ∘ c) y P)

def ScaledPresentationExistence : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.Admissible4 a X L 2 → 𝒢.NonexceptionalSUnitValuationBound a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.Size2 0 (size (L + 2 * endpointCutWeight a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * endpointCutWeight a 2) * Real.log X) ∧
      𝒢.weightedSimplex X (L + 3 * endpointCutWeight a 2) ϑ ∧ IsGenericScaledPresentation 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.IsStandard ρ c e

def ScaledPresentationSpecialization : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.Admissible4 a X L 3 → 𝒢.NonexceptionalSUnitValuationBound a X L ξ → 𝒮.Size2 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.weightedSimplex X L ϑ →
  IsGenericScaledPresentation 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.Regular2 c' t (𝒢.z.val ϑ) ∧ 𝒮.coord2 c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.logDeriv4 c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.derivationEvalMatrix 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.TangentDirectionsSpan (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.TangentDirectionsSpan c' t (𝒢.z.val ϑ) fun b k => (z b k : F)

def GenericSpanningTransfer : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  IsGenericScaledPresentation 𝒮 c t ϑ ξ → SpansAtSomeRegularPoint 𝒮 c z → 𝒮.TangentDirectionsSpan (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)

def ExceptionalOrBoundedGeneratorData (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.Size2 ρ g → 𝒮.IsStandard ρ c e →
  𝒮.Regular2 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.coord2 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    Exceptional2 (2 ^ G g) x ∨ HasBoundedTangentGeneratorData 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))

def CommonDenominatorHouseBound : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, IsIntegralWithHouseBound2 ((N + 2) ^ 4 * h) (D * x)

def IntegralTraceSpanningSelection : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (hRatePos : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, IsIntegralWithHouseBound2 b (z i k)) → 𝒮.TangentDirectionsSpan c t₀ hRatePos z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, IsIntegralWithHouseBound2 (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.TangentDirectionsSpan c t₀ hRatePos fun p k => (z' p k : E)

def TraceTangentDirectionBound : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ hRatePos (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.HasIntegralTangentRelations ρ (algebraMap ℚ E ∘ c) n z q t₀ hRatePos →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, IsIntegralWithHouseBound2 b (D * (q i I l k).coeff α)) → IsIntegralWithHouseBound2 (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.Regular2 (algebraMap ℚ F ∘ c) t ϑ →
    IsBoundedScaledTangentDirection 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)

def BoundedIntegralTangentGenerators : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → HasBoundedTangentGeneratorData 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ SpansAtSomeRegularPoint 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.Regular2 (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, IsBoundedScaledTangentDirection 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)

def TangentComplementOfSpanningDirections : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.coord2 c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → IsTangentData ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.TangentDirectionsSpan c t ϑ z →
  (∀ b, IsBoundedScaledTangentDirection 𝒮 ρ c t ϑ (z b) Λ) → HasBoundedTangentComplement x V A Λ

def TangentDataGermLift : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, Small2 X (size L) (ρ i)) → IsTangentData ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    Small2 X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.NonexceptionalSUnitValuationBound a X (L + endpointCutWeight a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.Admissible4 a X L 3 → ∀ i, 𝒢.derivationEvalMatrix 𝒢.D ξ (j i) = A i)

def ParameterEvaluationAssembly : Prop := GermBasicProperties → RationalParameterEvaluationBound
def GermChartLift : Prop := GrowthIterationProperties → (∀ a, EffectiveMonicGeneratorExists a (baseGrowth a)^[729]) → GermBasicProperties → HasTranscendenceBound → RationalParameterEvaluationBound → ScaledPresentationExistence
def ScaledSpecializationAssembly : Prop := ExtendedVars.PrimeDefects.MatchedGenerated.DerivationEvalFormula → GermBasicProperties → PerturbationStabilityStatement → RationalParameterEvaluationBound → ScaledPresentationSpecialization
def BoundedGeneratorDataAssembly : Prop := GrowthIterationProperties → HeightGrowth.HeightTransfer2 → HeightGrowth.SmallHeightSolutionExists → ∀ a G G', ForwardStep a G G' →
  genericTangentGeneratorExistence a G → generatorDataDefinable a G → standardRegularLocusDefinable a G → ExceptionalOrBoundedGeneratorData a G'
def IntegralTangentGeneratorAssembly : Prop := CommonDenominatorHouseBound → IntegralTraceSpanningSelection → TraceTangentDirectionBound → BoundedIntegralTangentGenerators
def VariableEliminationStep : Prop := GermBasicProperties → GermEmbeddingBase → GermPointExtension → TangentDataGermLift
def AtlasAssemblyStatement : Prop := GrowthIterationProperties → GermBasicProperties → TangentDataGermLift → ScaledPresentationExistence → ScaledPresentationSpecialization → GenericSpanningTransfer →
  (∀ a, ExceptionalOrBoundedGeneratorData a (baseGrowth a)^[9 ^ 5]) → BoundedIntegralTangentGenerators → TangentComplementOfSpanningDirections → TangentComplementTrichotomy
def TangentMinorPlaceSumAssembly : Prop := AbcCriteria.Compatibility.FinitePlaceRamificationDiscriminantBounds → HasDeterminantBound

end ArithmeticCore.V.AtlasAssembly
