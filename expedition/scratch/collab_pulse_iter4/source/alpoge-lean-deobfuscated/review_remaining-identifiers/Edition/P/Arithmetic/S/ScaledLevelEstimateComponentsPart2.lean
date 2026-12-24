/- Reading edition
Defines the propositions and explicit degree and height functions, built from iterated
growth functions, that together imply the scaled level estimates for a scaled embedding of
a rational tangent system.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2
import P.Arithmetic.F.ForwardGrowthAndExceptionalBoundsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2 HasBoundedMatchedGenerators MatchedGenerated)
open StatementData (ht)
open Fintype (card)

def ScaledDerivativeQuotientSize : Prop := ∀ (K γ σ τ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ → K) (l : σ ⊕ Fin r) (w : τ → K)
  (g₀ : ℕ) (φ : γ ⊕ Fin s → τ), w ∘ φ = Sum.elim c t → ∀ ζ : γ → τ, w ∘ ζ = z → ∀ i : τ,
  UnivariateCoefficientBound g₀ 𝒮.W → UnivariateCoefficientBound g₀ 𝒮.B → UnivariateCoefficientBound g₀ (𝒮.A l) → QuotOfSize2 g₀ w ϑ → 𝒮.Regular2 c t ϑ →
  QuotOfSize2 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.logDeriv4 c t ϑ (Sum.elim z 0) l)

def DirectionSelection : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (r : ℕ) (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), IsTangentFrameAt 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ,
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → ∀ (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.coord2 c t ϑ = x →
  (∀ j l, 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ (z' : Fin (card σ) → γ → F) (Λ : ℝ), 0 ≤ Λ → 𝒮.TangentDirectionsSpan c t ϑ z' →
  (∀ b, 𝒮.isScaledTangentDirection ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.logDerivMinor c t ϑ I ≠ 0 →
    (∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
        w (𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
        w (𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ) →
  MatchedGenerated 𝓛 c₀ x A (fun b l => x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) 0) l) Λ

def ExceptionalTransfer : Prop := HeightGrowth.HeightTransfer2 → ∀ (a : ℕ) (G G' : ℕ → ℕ), ForwardStep a G G' →
  genericTangentGeneratorExistence a G → standardRegularLocusDefinable a G → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] [Fintype ι] [Fintype κ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (ϑ : F) (x : σ ⊕ Fin r → F)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card σ + r ≤ a → 𝒮.Size2 ρ (G g) → 𝒮.IsStandard ρ c e →
  𝒮.Regular2 c (fun i => x (.inl (e i))) ϑ → 𝒮.coord2 c (fun i => x (.inl (e i))) ϑ = x →
  card ι ≤ G (G (G g)) → (∀ i, Bounded2 (G (G (G g))) (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (z : Fin (card σ) → γ → S) q t₀ hRatePos,
    𝒮.HasIntegralTangentRelations ρ c (G (G g)) z q t₀ hRatePos → HeightGrowth.HasCommonZeroAt Y c) →
  Exceptional2 (2 ^ G' g) (x ∘ .inl) ∨ HeightGrowth.HasCommonZeroAt Y (algebraMap F (AlgebraicClosure F) ∘ c)

def BoundedCertificateOfAuxiliaryVanishing : Prop := HeightGrowth.SmallHeightSolutionExists → ∀ (F γ σ ι κ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (s r n M : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded2 M (Y i)) →
  (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (y : ι → S), (∀ i, aeval (Sum.elim c y) (Y i) = 0) →
    ∃ (z : Fin (card σ) → γ → S) (q : _) (t₀ : _) (hRatePos : S), 𝒮.HasIntegralTangentRelations ρ c n z q t₀ hRatePos ∧
      (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)) →
  HeightGrowth.HasCommonZeroAt Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (y : Finset E) (z : Fin (card σ) → γ → E)
    (q : _) (t₀ : _) (hRatePos : E), 𝒮.HasIntegralTangentRelations ρ (algebraMap F E ∘ c) n z q t₀ hRatePos ∧
    finrank F E ≤ HeightGrowth.certificateBound M M ^ M ∧ y.card ≤ M ∧
    (∀ u ∈ y, ht u ≤ HeightGrowth.certificateBound M M ^ 3 * (1 + ∑ j, ht (c j))) ∧ (∀ b k, z b k ∈ y) ∧
    ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def scaledLevelDegreeBound (G : ℕ → ℕ) (g m r s : ℕ) : ℕ :=
  HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) ^ G (G (G g)) + G (G (G g)) +
    (G (G g) + 1) ^ ((m + r) ^ s + 1)

def scaledLevelHeightBound (G : ℕ → ℕ) (g m r s : ℕ) (S e₀ : ℝ) : ℝ :=
  ((scaledLevelDegreeBound G g m r s : ℝ) + 2) ^ 6 *
    ((HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) + e₀)

def LevelSizeEstimate : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), ForwardStep a G G' → ∀ (g m r s : ℕ) (H e₀ S : ℝ), s ≤ m →
  (m + r + 1) ^ (m + 1) ≤ a → 1 ≤ H → 0 ≤ e₀ → 0 ≤ S → S ≤ G g * (G g * H) →
  scaledLevelHeightBound G g m r s S e₀ ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * (H + |scaledLevelHeightBound G g m r s S e₀|) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) ∧
  (G g : ℝ) * H ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀)

def BoundedTangentGeneratorsOfEstimates : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), ForwardStep a G G' → ∀ (F γ σ : Type) [Field F] [NumberField F]
  [Fintype γ] [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), (card σ + r + 1) ^ (card σ + 1) ≤ a →
  IsTangentFrameAt 𝓛 c₀ x V A → ∀ ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ, (∀ i, 𝓛.ρ i = rename .inr (ρ i)) →
  ∀ (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (t : Fin 𝓛.s → F) (ϑ : F) (Λ₀ Λ : ℝ),
  t = (fun i => x (.inl (𝓛.e i))) → 𝒮.Size2 ρ (G g) → 0 ≤ Λ₀ → Λ₀ ≤ Λ → (∀ k, ht (c k) ≤ Λ) → 𝒮.Regular2 c t ϑ →
  𝒮.coord2 c t ϑ = x → QuotOfSize2 (G g) (Sum.elim c x) ϑ →
  (∀ j l, 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) →
  ∀ z' : Fin (card σ) → γ → F, (∀ b k, ht (z' b k) ≤ Λ₀) → 𝒮.TangentDirectionsSpan c t ϑ z' →
  (∀ b, 𝒮.isScaledTangentDirection ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.logDerivMinor c t ϑ I ≠ 0 →
    (∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
        w (𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
        w (𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp Λ₀) →
  HasBoundedMatchedGenerators 𝓛 c₀ x A (G' g) Λ

def ScaledLevelEstimates : Prop := BoundedTangentGeneratorsOfEstimates → ExceptionalTransfer → BoundedCertificateOfAuxiliaryVanishing → LevelSizeEstimate →
  ArithmeticCore.PointBounds2.ScaledPointBound

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
