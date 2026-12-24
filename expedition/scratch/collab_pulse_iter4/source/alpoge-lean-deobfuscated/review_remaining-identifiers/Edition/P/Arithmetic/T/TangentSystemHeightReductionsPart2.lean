/- Reading edition
Defines tangent-height and adapted-generator predicates for regular polynomial systems
over number fields, and states the reduction chain ending in a small auxiliary polynomial
for square systems.
-/

import P.Arithmetic.T.TangentChartsAndHeightReductionsPart2
import P.Arithmetic.P.ProjectiveHeightEstimateAssemblyPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.V.WittConstruction (IsPoint2)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open StatementData (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def HasPadicCorrection {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def HasHeightGap {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F) (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ), (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F, C.det ≠ 0 →
      (∀ w, (∀ a, HasPadicCorrection w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def height2 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r) (c : 𝓛.γ → F)

def IsTangentVectorAt (x v : σ ⊕ Fin r → F) : Prop := ∀ i, ∑ l, evaluationHom2 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure IsTangentFrameAt (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, evaluationHom2 c x (𝓛.ρ i) = 0
  isGood2 : aeval x (jacobian5 fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : IsRegularSystemAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, IsTangentVectorAt 𝓛 c x (V i)
  A_inl : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  hSolutions2 : ∀ k, IsTangentVectorAt 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evaluationHom2 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def HasPivotedQuotientProperty {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def MatchedGenerated {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, IsTangentVectorAt 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ logHouse m ≤ Λ ∧ (∀ w : FinitePlace F, HasPivotedQuotientProperty x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, HasPivotedQuotientProperty x A ν fun t => w t ≤ Real.exp Λ

def HasBoundedMatchedGenerators (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) ∧ MatchedGenerated 𝓛 c x A ν Λ

def normalizedColumnExchange {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F) (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : GaussianRayData ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def differenceQuotient (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def LocalAgreementHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : RationalPolynomialData σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → IsTangentFrameAt 𝓛 c x V A → MatchedGenerated 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (fieldConstant2 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J → HasHeightGap x V (J / k) →
  let z := normalizedColumnExchange ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (integerShift : InfinitePlace F → GaussianRayAgreement σ s 𝓛.s r) (κ₁ : FinitePlace F → GaussianRayAgreement σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range integerShift ∪ Set.range κ₁, κ.Regular2 z W) ∧
    (∀ (w : InfinitePlace F) i, w (differenceQuotient u (integerShift w).real ((integerShift w).systemVarData z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (differenceQuotient u (κ₁ w).real ((κ₁ w).systemVarData z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ negativeLocalLogSum (fun κ : GaussianRayAgreement σ s 𝓛.s r => differenceQuotient u κ.real (κ.coordinateProductMinorRatioTuple z D W l')) integerShift κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def EffectiveColumnExchangeModel : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.Size2 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → IsTangentFrameAt 𝓛 c₀ x V A →
  MatchedGenerated 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  (HasBoundedRelation (G g) (G g * (height2 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ImportedModel γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), IsStandard (G g) 𝓜 I ∧ 𝒩.classes.Size2 (G g) ∧
    VanishesOnIdeal I c ∧ (∀ k, ht (c k) ≤ G g * (height2 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), VanishesOnIdeal I c'' → IsPoint2 𝓜 c'' T Θ v' →
      𝒩.SizeParams 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPoint2 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, ht (v f) ≤ G g * (height2 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = normalizedColumnExchange ε x V A ν ∧
    ∀ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 (normalizedColumnExchange ε x V A ν) W → κ ∈ Set.range 𝒩.chart2

def TangentHeightAuxiliaryBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : RationalPolynomialData σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.Size2 g → IsTangentFrameAt 𝓛 c x V A → HasBoundedMatchedGenerators 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (height2 c + Λ + logDegreeDiscScale (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J → HasHeightGap x V (J / k) →
    HasBoundedRelation (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def TowerExponentBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ) (𝓛 : RationalPolynomialData (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s → 𝓛.Size2 (2 ^ 2 ^ L) →
  IsTangentFrameAt 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ towerExponent K k L : ℕ) * (height2 c + logDegreeDiscScale (2 ^ 2 ^ towerExponent K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → HasHeightGap x V (J / k) → HasBoundedRelation (2 ^ 2 ^ towerExponent K k L) (J / (Q + 1)) (x ∘ .inl)

def LocalAgreementReduction : Prop := ramifiedPlaceUniformizerBound → archimedeanPlacementBound → LocalAgreementHeightBound
def ColumnExchangeModelReduction : Prop := PolynomialBoundProperties → GrowthIterationProperties → ∀ a G G', FourPointHypotheses.ForwardStep a G G' → boundedHeightSpecialization a G → EffectiveColumnExchangeModel a G'
def TangentHeightAuxiliaryReduction : Prop := heightScaleProperties → GrowthIterationProperties → LocalAgreementHeightBound → GenericAuxiliaryExistenceForLargePrimes → ∀ a G G', FourPointHypotheses.ForwardStep a G G' →
  EffectiveColumnExchangeModel a G → LaurentFrameAuxiliaryBound a G → TangentHeightAuxiliaryBound a G'
def TowerExponentReduction : Prop := heightScaleProperties → GrowthIterationProperties → (∀ a, TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a 8)) → TowerExponentBound

end ArithmeticCore.UniformExplicitBoundsForm
