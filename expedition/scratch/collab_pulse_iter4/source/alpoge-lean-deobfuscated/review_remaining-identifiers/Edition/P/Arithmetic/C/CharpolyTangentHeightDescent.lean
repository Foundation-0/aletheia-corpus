/- Reading edition
States local and global estimates for log-derivative directions at characteristic
polynomial coefficients, and combines them with system reduction steps to bound heights by
explicit tower-growth constants.
-/

import P.Arithmetic.P.PivotedMinorsAndCramerExpansion
import P.Arithmetic.P.ProjectiveHeightEstimateReductions
import P.Arithmetic.T.TangentHeightAndRootInvariantStatements
import P.Vojta.R.RegularSystemWeightCut
import P.Arithmetic.R.RelativeRadicalHeightInequality

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open ArithmeticCore.V.Lifts3 (IsPoint2)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open StatementData (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def HasPadicCorrection {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def HasHeightGap {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, HasPadicCorrection w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def parameterHeight {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r) (c : 𝓛.γ → F)

def IsTangentVectorAt2 (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, evalParamsVars c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure IsTangentFrameAt (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evalParamsVars c x (𝓛.ρ i) = 0
  hJacobianNe2 : aeval x (jacobianDet9 fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : IsRegularSystemAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, IsTangentVectorAt2 𝓛 c x (V i)
  A_inl : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  hSolutions2 : ∀ k, IsTangentVectorAt2 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalParamsVars c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def HasPivotedQuotientProperty {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def MatchedGenerated {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, IsTangentVectorAt2 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ logHouse m ≤ Λ ∧ (∀ w : FinitePlace F, HasPivotedQuotientProperty x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, HasPivotedQuotientProperty x A ν fun t => w t ≤ Real.exp Λ

def HasBoundedMatchedGenerators2 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) ∧
        MatchedGenerated 𝓛 c x A ν Λ

def normalizedColumnExchange2 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : GaussianRayData ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def differenceQuotient (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def LocalModelEstimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : RationalPolynomialData σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → IsTangentFrameAt 𝓛 c x V A → MatchedGenerated 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (fieldConstant2 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      HasHeightGap x V (J / k) →
  let z := normalizedColumnExchange2 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (integerShift : InfinitePlace F → GaussianRayAgreement σ s 𝓛.s r)
      (κ₁ : FinitePlace F → GaussianRayAgreement σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range integerShift ∪ Set.range κ₁, κ.BoundedWithUnitMinors z W) ∧
    (∀ (w : InfinitePlace F) i, w (differenceQuotient u (integerShift w).real ((integerShift w).differenceQuotientData z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (differenceQuotient u (κ₁ w).real ((κ₁ w).differenceQuotientData z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ negLogPlaceSum (fun κ : GaussianRayAgreement σ s 𝓛.s r => differenceQuotient u κ.real (κ.scaledQuotientTuple z D W l')) integerShift κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def EffectiveColumnExchangeModel2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.Size2 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      IsTangentFrameAt 𝓛 c₀ x V A →
  MatchedGenerated 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  (HasBoundedRelation (G g) (G g * (parameterHeight c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ImportedModel γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), IsStandard (G g) 𝓜 I ∧
        𝒩.classes.Size2 (G g) ∧
    VanishesOnIdeal I c ∧ (∀ k, ht (c k) ≤ G g * (parameterHeight c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), VanishesOnIdeal I c'' →
        IsPoint2 𝓜 c'' T Θ v' →
      𝒩.SizeParams 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPoint2 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (parameterHeight c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = normalizedColumnExchange2 ε x V A ν ∧
    ∀ κ : GaussianRayAgreement σ s 𝓛.s r, κ.BoundedWithUnitMinors (normalizedColumnExchange2 ε x V A ν) W → κ ∈ Set.range 𝒩.chart2

def TangentHeightAuxiliaryBound2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Size2 g → IsTangentFrameAt 𝓛 c x V A →
      HasBoundedMatchedGenerators2 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (parameterHeight c + Λ + logDegreeDiscScale (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      HasHeightGap x V (J / k) →
    HasBoundedRelation (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def TowerExponentBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.Size2 (2 ^ 2 ^ L) →
  IsTangentFrameAt 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ towerExponent K k L : ℕ) *
      (parameterHeight c + logDegreeDiscScale (2 ^ 2 ^ towerExponent K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → HasHeightGap x V (J / k) →
      HasBoundedRelation (2 ^ 2 ^ towerExponent K k L) (J / (Q + 1)) (x ∘ .inl)

def LocalAgreementReduction2 : Prop := FinitePlaceIntegerSelection → archimedeanPlacementBound → LocalModelEstimates
def ColumnExchangeModelReduction2 : Prop := PolynomialBoundProperties → GrowthIterationProperties → ∀ a G G', FourPointHypotheses.ForwardStep a G G' → boundedHeightSpecialization a G →
    EffectiveColumnExchangeModel2 a G'
def TangentHeightAuxiliaryReduction2 : Prop := heightScaleProperties → GrowthIterationProperties → LocalModelEstimates → GenericAuxiliaryExistenceForLargePrimes → ∀ a G G',
    FourPointHypotheses.ForwardStep a G G' →
  EffectiveColumnExchangeModel2 a G → LaurentFrameAuxiliaryBound a G → TangentHeightAuxiliaryBound2 a G'
def TowerExponentReduction2 : Prop := heightScaleProperties → GrowthIterationProperties → (∀ a, TangentHeightAuxiliaryBound2 a (importedProjectiveLevelBound a 8)) → TowerExponentBound

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField Module ArithmeticCore.One ArithmeticCore.NumberFields
open StatementData (ht logarithmicRadical2)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def lmulCharpolyCoeffs (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def symmetricTowerExcess (x₀ : F) : ℝ := ht x₀ - logarithmicRadical2 x₀ - logRootDiscriminant F

variable {k} {d : ℕ}

def residueRatio (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((monicOfCoeffs (lmulCharpolyCoeffs k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (monicOfCoeffs (lmulCharpolyCoeffs k d x₀))))

def IsRootInvariantTangentLift2 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ reflectedAuxiliaryList γ, PowerSeries.coeff 0 f = 0 → f = 0

def directionalLogDeriv2 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def IsHeightRelation {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def RestrictsToPositivePower (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def InvariantTangentHeightBound : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ factorialBound d ∧
  (∀ i, V.Vojta.Bounded2 (factorialBound d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → IsHeightRelation ξ (lmulCharpolyCoeffs k d x₀) v →
    HasHeightGap (fun i : {i // MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * symmetricTowerExcess x₀ - factorialBound d)

def rootLogDerivRationalExponent : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ recursiveCoeffs n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ recursiveCoeffs n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (logDerivativeAtZero s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (logDerivativeAtZero x - ρ * e) < 1

def RootSeriesFactorization2 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    monicOfCoeffs (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (residueRatio x₀ u)

def ResidueRatioPlaceBound2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f)) ≤ 1) →
    w (residueRatio x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (residueRatio x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (residueRatio x₀ u) < 1

def ResidueRatioEmbeddingMinor2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (residueRatio x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (residueRatio x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (residueRatio x₀ (v b))).det

def PlaceRestrictionFormulas : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def RamificationDiscriminantBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), RestrictsToPositivePower P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * logRootDiscriminant F

def ComplementaryHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def finitePlaceResidueRatioBound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (transferCost : FinitePlace F → ℝ),
      (∀ P ∉ s, transferCost P = 0) ∧
    ∑ P ∈ s, transferCost P ≤ finrank ℚ F * (logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), RestrictsToPositivePower P w →
      (∀ t : k, ∃ γ, IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
        w (directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)) ≤ 1) →
      P (residueRatio x₀ u) ≤ Real.exp (transferCost P) * min (P x₀) (P (1 - x₀))

def LogDerivTangentHeightBound2 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ∧
      ∀ b, V b l / x l = directionalLogDeriv2 (lmulCharpolyCoeffs k d x₀) (v b) f) →
  HasHeightGap x V (s * symmetricTowerExcess x₀ - factorialBound d)

def rootLogDerivExponentReduction : Prop := SplitCompanionAevalCharpoly → PowerSeriesSplittingWithSeparatedRoots → CoeffBoundOfCriticalPointsAwayFromOne → rootLogDerivRationalExponent
def ConjugateRootFactorization : Prop := ReflectedAuxiliaryListProperties → PowerSeriesSplittingWithSeparatedRoots → RootSeriesFactorization2
def LocalLogFactorBound : Prop := ReflectedAuxiliaryListProperties → RootSeriesFactorization2 → RootValuationLogDerivativeTransfer → NonarchimedeanRootLogDerivativeBound →
    rootLogDerivRationalExponent → ResidueRatioPlaceBound2
def LogFactorMinor : Prop := RootSeriesFactorization2 → ResidueRatioEmbeddingMinor2
def finitePlaceBoundReduction : Prop := ResidueRatioPlaceBound2 → RamificationDiscriminantBound → finitePlaceResidueRatioBound
def LogDerivTangentHeightReduction2 : Prop := ResidueRatioPlaceBound2 → ResidueRatioEmbeddingMinor2 → PlaceRestrictionFormulas → ComplementaryHeightBound → finitePlaceResidueRatioBound → LogDerivTangentHeightBound2
def BoundedIntegralSymbols : Prop := ReflectedAuxiliaryListProperties → LogDerivTangentHeightBound2 → InvariantTangentHeightBound

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open StatementData (ht expTower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def isRegularAtPoint : Prop := IsRegularSystemAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def IsCompatible4 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalParamsVars c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def CharZeroFieldReduction : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  isRegularAtPoint 𝓛 c a → ∃ v, IsCompatible4 𝓛 c a v

def PowerSeriesLifting : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  IsRegularSystemAt T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def RegularStateReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.Size2 g → isRegularAtPoint 𝓛 c a → HasBoundedRelation g h (a ∘ 𝓛.e) →
      ∃ (subSystem2 : RationalPolynomialData (Fin d) 0) (c' : subSystem2.γ → k),
    subSystem2.Size2 ((g + 2) ^ (d + 3)) ∧ isRegularAtPoint subSystem2 c' a ∧ subSystem2.s + 1 = 𝓛.s ∧ parameterHeight c' ≤
        parameterHeight c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def zeroDimHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.Size2 g → isRegularAtPoint 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * parameterHeight c

def SmallAuxPolynomialOrFormalTangentLifts2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.Size2 g → isRegularAtPoint 𝓛 c a →
  IsCompatible4 𝓛 c a v → (∀ i, Bounded2 g (ξ i)) → HasBoundedRelation (G g) (G g * parameterHeight c) (a ∘ 𝓛.e) ∨
      IsHeightRelation ξ a v

def BoundedTangentCoordinateExtension2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.Size2 g →
  isRegularAtPoint 𝓛 c a → IsCompatible4 𝓛 c a v → (∀ i, Bounded2 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (subSystem2 : RationalPolynomialData (Fin 𝓛.s) r) (c' : subSystem2.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ subSystem2.s = 𝓛.s ∧
        subSystem2.Size2 (2 * g + 1) ∧
    parameterHeight c' = parameterHeight c ∧ IsTangentFrameAt subSystem2 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ x l = aeval a P

def charpolyCoeffHeightComparison : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (lmulCharpolyCoeffs k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded2 e P → ht (aeval (lmulCharpolyCoeffs k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def TangentHeightMonotonicity2 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → HasHeightGap (x ∘ f) (V.submatrix id f) g →
      HasHeightGap x V g'

def HeightComparison : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Size2 (2 ^ 2 ^ L) →
  isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L : ℕ) * (parameterHeight c + logDegreeDiscScale (2 ^ 2 ^ factorialTowerBound d n L) k) ≤ ht x₀ →
  HasBoundedRelation (2 ^ 2 ^ factorialTowerBound d n L) (ht x₀ / (Q + 1)) (lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e)

def descend_point_through_preimmersion (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => importedProjectiveLevelBound d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ factorialTowerBound d n L + 1) ^ d * descend_point_through_preimmersion d n s
                  (factorialTowerBound d n L + d + 3) + 2) ^ 2 ^ 2 ^ factorialTowerBound d n L

def descentHeightConstant (d n : ℕ) : ℕ := 2 * descend_point_through_preimmersion d n d (d + n + 2)
def descentLevelConstant (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => factorialTowerBound d n L + d + 3)^[d] (d + n + 2)

def StateReductionOfLift : Prop := Growth5.CutOutInWeight2 → RegularStateReduction
def ZeroDimensionalHeightBound : Prop := ∀ b G G', FourPointHypotheses.ForwardStep b G G' → Implicit.ImplicitDerivativeHeightBound G → boundedAlgebraicRelation b G →
    zeroDimHeightBound b G'
def TangentRelation : Prop := PowerSeriesLifting → ∀ b G G', FourPointHypotheses.ForwardStep b G G' → QuotientHeightBound G →
    boundedAlgebraicRelation b G →
  SmallAuxPolynomialOrFormalTangentLifts2 b G'
def HeightIterationStep : Prop := heightScaleProperties → GrowthIterationProperties → CharZeroFieldReduction →
    (∀ d, SmallAuxPolynomialOrFormalTangentLifts2 d (importedProjectiveLevelBound d 3)) → BoundedTangentCoordinateExtension2 →
  charpolyCoeffHeightComparison → TangentHeightMonotonicity2 → InvariantTangentHeightBound → TowerExponentBound → HeightComparison
def TowerHeightBound : Prop := heightScaleProperties → RegularStateReduction → (∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d 3)) →
    charpolyCoeffHeightComparison → HeightComparison →
  ∀ d n : ℕ, sourceRelativeAt d n (descentHeightConstant d n) (descentLevelConstant d n)
def descentConstantsTowerBound : Prop := GrowthIterationProperties → ∀ d n : ℕ,
  descentHeightConstant d n ≤ expTower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  descentLevelConstant d n ≤ expTower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end ArithmeticCore.UniformExplicitBoundsForm

end
