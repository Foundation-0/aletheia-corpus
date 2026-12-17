/- Reading edition
Introduces scaled embeddings given by a monic polynomial with coordinate ratios, defines
regularity, tangent and spanning conditions, and states existence, definability,
denominator-bound and implication steps linking them through forward growth bounds.
-/

module
public import P.Vojta.R.RationalTangentSystemHypothesesPart2
public import P.Vojta.Q.QuantitativeEliminationInterfacesPart2
public import P.Vojta.L.LogJacobianSpecializationFramework
public import P.Arithmetic.E.EffectiveNullstellensatzStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)

structure ScaledEmbedding (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace ScaledEmbedding
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def Size2 (g : ℕ) : Prop := card γ ≤ g ∧ UnivariateCoefficientBound g 𝒮.W ∧ UnivariateCoefficientBound g 𝒮.B ∧ (∀ l, UnivariateCoefficientBound g (𝒮.A l)) ∧
  ∀ i, Bounded2 g (ρ i)

def coord2 (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S := evalCoeffPoly c t ϑ (𝒮.A l) / evalCoeffPoly c t ϑ 𝒮.B

def Regular2 (t : Fin s → S) (ϑ : S) : Prop := evalCoeffPoly c t ϑ 𝒮.W = 0 ∧ evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧
  ∀ l, 𝒮.coord2 c t ϑ l ≠ 0

def residueRatio (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalCoeffPoly c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalCoeffPoly c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W)

def logDeriv4 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.residueRatio c t ϑ z (𝒮.A l) / evalCoeffPoly c t ϑ (𝒮.A l) - 𝒮.residueRatio c t ϑ z 𝒮.B / evalCoeffPoly c t ϑ 𝒮.B

def logDerivMinor (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

def IsStandard (e : Fin s ↪ σ) : Prop := ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
  𝒮.Regular2 (algebraMap S S' ∘ c) t ϑ → (∀ i, aeval (𝒮.coord2 (algebraMap S S' ∘ c) t ϑ) (ρ i) = 0) ∧
    ∀ j, 𝒮.coord2 (algebraMap S S' ∘ c) t ϑ (.inl (e j)) = t j

def isScaledTangentDirection (t : Fin s → S) (ϑ : S) (z : γ → S) : Prop := ∀ i, ∑ l, aeval (𝒮.coord2 c t ϑ) (pderiv l (ρ i)) *
  (𝒮.coord2 c t ϑ l * 𝒮.logDeriv4 c t ϑ (Sum.elim z 0) l) = 0

def TangentDirectionsSpan (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) : Prop := ∀ v : σ → S, ∃ (y : Fin s → S) (y' : Fin r' → S),
  ∀ i, v i = 𝒮.logDeriv4 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i)

def HasIntegralTangentRelations (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (hRatePos : S) :
    Prop := (∀ b I l k, (q b I l k).totalDegree ≤ n) ∧ 𝒮.Regular2 c t₀ hRatePos ∧ 𝒮.TangentDirectionsSpan c t₀ hRatePos z ∧
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap S S' ∘ c
    𝒮.Regular2 c' t ϑ → ∀ b, 𝒮.isScaledTangentDirection ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.logDerivMinor c' t ϑ I ≠ 0 →
      let v := 𝒮.logDeriv4 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
      (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
        ∑ k, aeval (fun I' => 𝒮.logDerivMinor c' t ϑ I' / 𝒮.logDerivMinor c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end ScaledEmbedding

variable (a : ℕ) (G : ℕ → ℕ)

def RationalExpressionDegreeBound : Prop := ∀ (g s : ℕ) (κ K ι : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] [Finite ι]
  (t : Option (Fin s) → K) (W den : MvPolynomial (Option (Fin s)) κ) (num : Option ι → MvPolynomial (Option (Fin s)) κ)
  (f : Option ι → K), s ≤ a → W ≠ 0 → W.totalDegree ≤ g → aeval t W = 0 → den.totalDegree ≤ g → aeval t den ≠ 0 →
  (∀ o, (num o).totalDegree ≤ g ∧ aeval t den * f o = aeval t (num o)) → AlgebraicIndependent κ (t ∘ some) →
  IsIntegral (Algebra.adjoin κ (Set.range (f ∘ some))) (f none) → ∃ q : Polynomial (MvPolynomial ι κ), q.Monic ∧
    q.natDegree ≤ G g ∧ (∀ k, (q.coeff k).totalDegree ≤ G g) ∧ q.eval₂ (aeval (f ∘ some)).toRingHom (f none) = 0

def genericTangentGeneratorExistence : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (s r g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (e : Fin s ↪ σ) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), card σ + r ≤ a →
  𝒮.Size2 ρ g → 𝒮.IsStandard ρ c e → 𝒮.Regular2 c t ϑ → AlgebraicIndependent ℚ (𝒮.coord2 c t ϑ ∘ .inl) →
    ∃ (z : Fin (card σ) → γ → Ω), ∃ q t₀ hRatePos, 𝒮.HasIntegralTangentRelations ρ c (G g) z q t₀ hRatePos

def generatorDataDefinable : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r n g : ℕ)
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ, s ≤ card σ → (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.Size2 ρ g →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ G g ∧ (∀ i, Bounded2 (G g) (Y i)) ∧
    ∀ (S : Type) [Field S] [CharZero S] (c : γ → S),
      (∀ (z : Fin (card σ) → γ → S) q t₀ hRatePos, 𝒮.HasIntegralTangentRelations ρ c n z q t₀ hRatePos → HeightGrowth.HasCommonZeroAt Y c) ∧
      ∀ y : ι → S, (∀ i, aeval (Sum.elim c y) (Y i) = 0) → ∃ (z : Fin (card σ) → γ → S), ∃ q t₀ hRatePos,
        𝒮.HasIntegralTangentRelations ρ c n z q t₀ hRatePos ∧ (∀ b k, z b k ∈ Set.range y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (Set.range y)

def standardRegularLocusDefinable : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ
  (e : Fin s ↪ σ), card σ + r ≤ a → 𝒮.Size2 ρ g → ∃ (κ : Type) (_ : Fintype κ) (V : κ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ),
    (∀ i, Bounded2 (G g) (V i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (x : σ → S) (c : γ → S) (ϑ : S),
      (∃ y, ∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (V i) = 0) ↔
        𝒮.IsStandard ρ c e ∧ 𝒮.Regular2 c (x ∘ e) ϑ ∧ 𝒮.coord2 c (x ∘ e) ϑ ∘ .inl = x

def integralGeneratorDenominatorBound : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E]
  (s r n N : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ hRatePos,
  𝒮.HasIntegralTangentRelations ρ (algebraMap ℚ E ∘ c) n z q t₀ hRatePos → Module.finrank ℚ E ≤ N → y.card ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
    ∃ (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ), 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ (N + 2) ^ 6 * h ∧
      (∀ b k, ht (z' b k : ℚ) ≤ (N + 2) ^ 6 * h) ∧ 𝒮.TangentDirectionsSpan (algebraMap ℚ E ∘ c) t₀ hRatePos (fun b k => (z' b k : E)) ∧
      ∀ (t : Fin s → ℚ) (ϑ : ℚ), 𝒮.Regular2 c t ϑ → ∀ b, 𝒮.isScaledTangentDirection ρ c t ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.logDerivMinor c t ϑ I ≠ 0 → (∀ I', placeNorm w (𝒮.logDerivMinor c t ϑ I') ≤ placeNorm w (𝒮.logDerivMinor c t ϑ I)) →
        (∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          placeNorm w (m₀ * 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => z' b k) v) l) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def KernelGeneratorAlternative : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r) (g : ℕ) (x : σ ⊕ Fin r → ℚ) V A
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a → (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A →
  let t := fun i => x (.inl (𝓛.e i))
  HasBoundedRelation (G g) (G g * 𝓛.height2) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ),
    𝒮.Size2 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * 𝓛.height2) ∧ 𝒮.IsStandard ρ c 𝓛.e ∧ 𝒮.Regular2 c t ϑ ∧ 𝒮.coord2 c t ϑ = x ∧
    QuotOfSize2 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin 𝓛.s → E) (hRatePos : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ hRatePos →
      𝒮.TangentDirectionsSpan (algebraMap ℚ E ∘ c) t₀ hRatePos (fun b k => (z b k : E)) →
        HasBoundedRelation (G g) (G g * (𝓛.height2 + |h|)) t ∨ 𝒮.TangentDirectionsSpan c t ϑ fun b k => (z b k : ℚ)

def integralEquationFromNormalization : Prop := HeightGrowth.NoetherNormalization2 → Size2.MonicRelationDegreeBound →
  ∀ a G G', ForwardStep a G G' → RationalExpressionDegreeBound a G'
def genericGeneratorsFromIntegralEquation : Prop := LogJacobianBounds.SeparatingLogValuation → LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality →
  ∀ a G G', ForwardStep a G G' → RationalExpressionDegreeBound a G → genericTangentGeneratorExistence a G'
def definabilityFromForwardStep : Prop := ∀ a G G', ForwardStep a G G' → generatorDataDefinable a G' ∧ standardRegularLocusDefinable a G'
def PointBoundReduction : Prop := Main7.SubstMap.RegularSystemExtension → ∀ a G G', ForwardStep a G G' → QuotientHeightBound G →
  boundedAlgebraicRelation a G → EffectiveMonicGeneratorExists a G → BoundedInverseAtRoot G → KernelGeneratorAlternative a G'
def ScaledPointBound : Prop := HeightGrowth.HeightTransfer2 → HeightGrowth.SmallHeightSolutionExists → integralGeneratorDenominatorBound → ∀ a G G', ForwardStep a G G' →
  KernelGeneratorAlternative a G → genericTangentGeneratorExistence a G → generatorDataDefinable a G → standardRegularLocusDefinable a G →
  AuxiliaryOrTangentAlternative a G' fun g => 2 ^ G' g

end ArithmeticCore.V.FourPointHypotheses
