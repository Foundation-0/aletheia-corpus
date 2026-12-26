/- Reading edition
States the propositions for each stage of the point bound argument, including minor height
bounds, auxiliary polynomial alternatives, generator bounds, elimination steps and the
implications linking them.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart3
import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2
import P.Arithmetic.T.TangentSystemHeightReductionsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2
open MvPolynomial NumberField Module Height ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2 HasBoundedMatchedGenerators HasHeightGap)
open StatementData (ht expTower)
open Fintype (card)

def TangentMinorHeightBound (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsTangentData ρ x v →
      Exceptional2 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * parameterBound4 (E g) F

def ExplicitTangentAndRadicalBounds : Prop := TangentMinorHeightBound fun g => expTower 3 (10 ^ 15 * (g + 1) ^ 5)

variable (a : ℕ) (G : ℕ → ℕ)

def AuxiliaryOrTangentAlternative (Y : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a →
  (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → Exceptional2 (Y g) (x ∘ .inl) ∨
    (HasBoundedRelation (G g) (Y g * (height2 c₀ + fieldConstant2 F)) fun i => x (.inl (𝓛.e i))) ∨
    HasBoundedMatchedGenerators 𝓛 c₀ x A (G g) (Y g * (height2 c₀ + fieldConstant2 F))

def SpecialisedGeneratorBounds : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) ρ (c : γ → F) (h : ℝ) (y : Finset E)
  (z : Fin (card σ) → γ → E) q t₀ hRatePos, 𝒮.HasIntegralTangentRelations ρ (algebraMap F E ∘ c) n z q t₀ hRatePos → finrank F E ≤ N → y.card ≤ N →
  (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → ∃ z' : Fin (card σ) → γ → F,
    (∀ b k, ht (z' b k) ≤ (N + 2) ^ 6 * (h + fieldConstant2 F)) ∧
    𝒮.TangentDirectionsSpan (algebraMap F E ∘ c) t₀ hRatePos (fun b k => algebraMap F E (z' b k)) ∧
    ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular2 c t ϑ → ∀ b, 𝒮.isScaledTangentDirection ρ c t ϑ (z' b) ∧ ∀ I v, 𝒮.logDerivMinor c t ϑ I ≠ 0 →
      (∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) (I j) = 0) → ∀ l,
        (∀ w : FinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
          w (𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) l) ≤ 1) ∧
        ∀ w : InfinitePlace F, (∀ I', w (𝒮.logDerivMinor c t ϑ I') ≤ w (𝒮.logDerivMinor c t ϑ I)) →
          w (𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) v) l) ≤ Real.exp ((N + 2) ^ 6 * (h + fieldConstant2 F))

def KernelGeneratorAlternative : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (g : ℕ) (x : σ ⊕ Fin r → F) V A (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), card σ + r ≤ a →
  (∀ i, 𝓛.ρ i = rename .inr (ρ i)) → 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A →
  let t := fun i => x (.inl (𝓛.e i))
  HasBoundedRelation (G g) (G g * height2 c₀) t ∨ ∃ (γ : Type) (_ : Fintype γ) (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r)) (c : γ → F) (ϑ : F),
    𝒮.Size2 ρ (G g) ∧ (∀ k, ht (c k) ≤ G g * height2 c₀) ∧ 𝒮.IsStandard ρ c 𝓛.e ∧ 𝒮.Regular2 c t ϑ ∧ 𝒮.coord2 c t ϑ = x ∧
    QuotOfSize2 (G g) (Sum.elim c x) ϑ ∧ (∀ j l, 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin 𝓛.s → E) (hRatePos : E) (h : ℝ),
      (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular2 (algebraMap F E ∘ c) t₀ hRatePos →
      𝒮.TangentDirectionsSpan (algebraMap F E ∘ c) t₀ hRatePos (fun b k => algebraMap F E (z b k)) →
        HasBoundedRelation (G g) (G g * (height2 c₀ + |h|)) t ∨ 𝒮.TangentDirectionsSpan c t ϑ z

def TangentParameterReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (h : ℝ), card σ ≤ a → 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A →
  (HasBoundedRelation g h fun i => x (.inl (𝓛.e i))) → ∃ (extendedLattice : RationalPolynomialData σ r) (c' : extendedLattice.γ → F) (A' : _), extendedLattice.Size2 (G g) ∧
    IsTangentFrameAt extendedLattice c' x V A' ∧ extendedLattice.s < 𝓛.s ∧ height2 c' ≤ height2 c₀ + G g * h ∧ ∀ i f, 𝓛.ρ i = rename .inr f → extendedLattice.ρ i = rename .inr f

def ZeroParameterHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, card σ + r ≤ a → 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → 𝓛.s = 0 →
  ∑ l, ht (x l) ≤ G g * height2 c₀

def InitialTangentSystemExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), (∀ i, Bounded2 g (ρ i)) →
  (∀ l, x l ≠ 0) → IsTangentData ρ x v → ∃ (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size2 g ∧
    IsTangentFrameAt 𝓛 c₀ x (Matrix.of v) A ∧ 𝓛.s = card σ ∧ height2 c₀ = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def IsGrowthBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r K k δ l y g Q : ℕ) (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (H η : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → ∑ i, ht (x i) = H → HasHeightGap x V (H / k) → logDegreeDiscScale (G (G g)) F ≤ η →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * (height2 c₀ + η) ≤ H →
    Exceptional2 (2 ^ G g) (x ∘ .inl) ∨ ∃ (extendedLattice : RationalPolynomialData σ r) (c' : extendedLattice.γ → F) (A' : Matrix (Fin extendedLattice.s) (σ ⊕ Fin r) F),
      extendedLattice.Size2 (G^[3] g) ∧ IsTangentFrameAt extendedLattice c' x V A' ∧ extendedLattice.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → extendedLattice.ρ i = rename .inr f) ∧
      height2 c' ≤ height2 c₀ + G^[3] g * max (2 ^ G g * (height2 c₀ + η)) (H / ((Q : ℝ) + 1))

def TangentRelationFromHeightGap : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → F) (v : σ → σ ⊕ Fin r → F), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded2 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → IsTangentData ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) * (1 + logDegreeDiscScale (G^[3 * K + 3] g) F) ≤ ∑ l, ht (x l) →
  HasHeightGap x (Matrix.of v) ((∑ l, ht (x l)) / k) → Exceptional2 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def TangentMinorHeightBound2 : Prop := ∀ (F σ ι ι' : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → F)
  (v : σ → ι → F) (x' : ι' → F) (v' : σ → ι' → F) (f : ι → ι') (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, tangentLogMinor x v (a w) ≠ 0) →
  (∀ w, tangentLogMinor x v (b w) ≠ 0) →
    HasHeightGap x' (Matrix.of v') (placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b / finrank ℚ F - card σ ^ 2)

def NonzeroTangentExtension : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), 0 < g → (∀ i, Bounded2 g (ρ i)) →
  IsTangentData ρ x v → (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → F)
    (v' : σ → _ → F) (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded2 (2 * g) (ρ' i)) ∧
      IsTangentData ρ' x' v' ∧ (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def LinearPeriodBounds : Prop := IntegralScalingEstimates → SpecialisedGeneratorBounds
def PointBoundReduction : Prop := Main7.SubstMap.RegularSystemExtension → ∀ a G G', ForwardStep a G G' → QuotientHeightBound G →
  boundedAlgebraicRelation a G → EffectiveMonicGeneratorExists a G → BoundedInverseAtRoot G → divisorHeightBound a G → KernelGeneratorAlternative a G'
def ScaledPointBound : Prop := heightScaleProperties → HeightGrowth.HeightTransfer2 → HeightGrowth.SmallHeightSolutionExists → SpecialisedGeneratorBounds →
  ∀ a G G', ForwardStep a G G' → KernelGeneratorAlternative a G → genericTangentGeneratorExistence a G → generatorDataDefinable a G → standardRegularLocusDefinable a G →
  AuxiliaryOrTangentAlternative a G' fun g => 2 ^ G' g
def TangentReductionFromWeightCutout : Prop := QuantitativeMatrixDescent.CutOutInWeight2 → ∀ a G G', ForwardStep a G G' → TangentParameterReduction a G'
def ZeroParameterBoundFromRelations : Prop := ∀ a G G', ForwardStep a G G' → Lang2.ImplicitDerivativeHeightBound G → boundedAlgebraicRelation a G → ZeroParameterHeightBound a G'
def SuccessiveProductStepStatement : Prop := heightScaleProperties → ∀ a G, IsGrowthFunction a G → (AuxiliaryOrTangentAlternative a G fun g => 2 ^ G g) →
  UniformExplicitBoundsForm.TangentHeightAuxiliaryBound a G → TangentParameterReduction a G → IsGrowthBound a G
def HeightGapRelationFromReduction : Prop := heightScaleProperties → InitialTangentSystemExists → ExtendedVars.PrimeDefects.QuantitativeMatrixDescent.DescentScaleSchedule → ∀ a G, IsGrowthFunction a G →
  IsGrowthBound a G → ZeroParameterHeightBound a G → TangentRelationFromHeightGap a G
def TangentBoundFromDetBound : Prop := AbcCriteria.Compatibility.NonarchimedeanDetRankOneUpdateBound → TangentMinorHeightBound2
def ExceptionalSplitStatement : Prop := heightScaleProperties → GrowthIterationProperties → SmallHeight.PlaceLogJacobianBound → holdsAfterForwardStep QuotientHeightBound → holdsAfterForwardStep TangentUniquenessAndQuotientBounds → TangentMinorHeightBound2 →
  NonzeroTangentExtension → IteratedGrowthTripleTowerBound → (∀ a, TangentRelationFromHeightGap a (baseGrowth a)^[9 ^ 9]) → ExplicitTangentAndRadicalBounds

end ArithmeticCore.PointBounds2
