/- Reading edition
Defines normalized tangent data, charts built from leading minors, and their Laurent
encodings, then states reductions connecting local estimates and auxiliary polynomial
lifting to height bounds.
-/

module
public import P.Vojta.R.RationalTangentSystemHypothesesPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.One
open MvPolynomial NumberField AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)
open ArithmeticCore.V.WittConstruction (IsPoint2)
open ArithmeticCore.UniformSelection.Core (ImportedModel)

section MatrixSection
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def updatedLeadingMinor (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end MatrixSection

def LeadingMinorPivotBounds : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι),
  lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι, (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n,
    (∀ l, w (updatedLeadingMinor M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ, (∀ l, w (M l i) ≤ B) →
      w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def BorderedMinorLinearCombination : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (i : Fin n),
  lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, updatedLeadingMinor M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure GaussianRayData (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def GaussianRayData.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : GaussianRayData ι s s' r' S) : GaussianRayData ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def normalizedColumnExchange {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ) (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : GaussianRayData ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure GaussianRayAgreement (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace GaussianRayAgreement
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : GaussianRayAgreement σ s s' r) {S : Type} [CommRing S]
  (z : GaussianRayData (σ ⊕ Fin r) s s' r' S)

def IsAdmissible12 (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def kindWeight (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def forms2 : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def leadingMinor (i : Fin (s + r + 1)) : S := lead (κ.forms2 z) κ.τ i

def base_proof : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def kindOneTerm (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def systemVarData : SystemVarIndex (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.base_proof z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind = 1 then updatedLeadingMinor (κ.forms2 z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.leadingMinor z (j.natAdd s).succ, 1 - κ.kindOneTerm (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l = κ.i₀ then 0 else updatedLeadingMinor (κ.forms2 z) κ.τ (j.natAdd s) l,
      κ.leadingMinor z (j.natAdd s).succ, κ.kindOneTerm (s + j) - κ.kindOneTerm (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.leadingMinor z (j.natAdd s).succ, (if κ.real then 2 ^ (s + r) else 1) * κ.leadingMinor z (j.natAdd s).castSucc,
      κ.kindOneTerm (s + j + 1) - κ.kindOneTerm (s + j), 0)

def coordinateProductMinorRatioTuple (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.leadingMinor z (Fin.last _) ^ l', κ.leadingMinor z ⟨s, by omega⟩ ^ l',
    l' * (κ.kindOneTerm (s + r) - κ.kindOneTerm s) - κ.kindWeight D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def Regular2 (W : ℕ) : Prop := κ.IsAdmissible12 W ∧ IsUnit (κ.base_proof z) ∧ ∀ i, IsUnit (κ.leadingMinor z i)
end GaussianRayAgreement

def differenceQuotient (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def LocalAgreementHeightBound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ) (𝓛 : RationalPolynomialData σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → 𝓛.FieldInequalityAt x V A →
  𝓛.MatchedGenerated x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
  HasHeightGap x V (J / k) → let z := normalizedColumnExchange ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (integerShift : InfinitePlace ℚ → GaussianRayAgreement σ s 𝓛.s r) (κ₁ : FinitePlace ℚ → GaussianRayAgreement σ s 𝓛.s r),
    (∀ b, StatementData.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧ (∀ κ ∈ Set.range integerShift ∪ Set.range κ₁, κ.Regular2 z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (differenceQuotient u (integerShift w).real ((integerShift w).systemVarData z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (differenceQuotient u (κ₁ w).real ((κ₁ w).systemVarData z i)) ≤ 1) ∧
    J ≤ negativeLocalLogSum (fun κ : GaussianRayAgreement σ s 𝓛.s r => differenceQuotient u κ.real (κ.coordinateProductMinorRatioTuple z D W l')) integerShift κ₁

structure EncodesPermutation (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : GaussianRayData (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  chart2 : ψ → GaussianRayAgreement σ s s' r
  classes : MonomialChartData Φ (Bool × Bool) ψ (SystemVarIndex (σ ⊕ Fin r) r' r)

def RepresentsDifferenceQuotient {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ))) (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def EncodesPermutation.SizeParams {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r)
    (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, evaluationHom2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evaluationHom2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (jacobian5 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evaluationHom2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evaluationHom2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evaluationHom2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.chart2 f).Regular2 z W ∧ RepresentsDifferenceQuotient v (𝒩.chart2 f).real (some (𝒩.classes.β f)) ((𝒩.chart2 f).coordinateProductMinorRatioTuple z D W l') ∧
    ∀ i, RepresentsDifferenceQuotient v (𝒩.chart2 f).real (𝒩.classes.z f i) ((𝒩.chart2 f).systemVarData z i)

def GenericAuxiliaryExistenceForLargePrimes : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  (𝓜 : ImportedModel γ 𝓛.s Φ Unit) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ) (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) = r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), VanishesOnIdeal I c → IsPoint2 𝓜 c T Θ v →
    𝒩.SizeParams 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, VanishesOnIdeal I c → HasGenericHomogeneousRepresentation 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def EffectiveColumnExchangeModel (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : RationalPolynomialData σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.Size2 g → card γ' ≤ g → (∀ k, StatementData.ht (c' k) ≤ Λ) →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.FieldInequalityAt x V A → 𝓛.MatchedGenerated x A ν Λ →
  (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  (HasBoundedRelation (G g) (G g * (𝓛.height2 + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ImportedModel γ 𝓛.s Φ Unit) (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), IsStandard (G g) 𝓜 I ∧ 𝒩.classes.Size2 (G g) ∧
    VanishesOnIdeal I c ∧ (∀ k, StatementData.ht (c k) ≤ G g * (𝓛.height2 + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), VanishesOnIdeal I c'' → IsPoint2 𝓜 c'' T Θ v' →
      𝒩.SizeParams 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsPoint2 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧ (∀ f, StatementData.ht (v f) ≤ G g * (𝓛.height2 + Λ + ∑ l, StatementData.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = normalizedColumnExchange ε x V A ν ∧
    ∀ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 (normalizedColumnExchange ε x V A ν) W → κ ∈ Set.range 𝒩.chart2

def TranslationBoundOfSmallAuxPolynomial : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  HasBoundedRelation e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → UniformSelection.Core.IsTranslationBound e m J t

def LocalAgreementReduction : Prop := LeadingMinorPivotBounds → BorderedMinorLinearCombination → LocalAgreementHeightBound
def GenericAuxiliaryExistenceFromInputs : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → BorderedMinorLinearCombination → WeightedWittAuxiliaryExists → GenericWittApproximation → AdaptedRescalingRepresentation → GenericAuxiliaryExistenceForLargePrimes
def ColumnExchangeModelReduction : Prop := PolynomialBoundProperties → GrowthIterationProperties → ∀ a G G', FourPointHypotheses.ForwardStep a G G' → boundedHeightSpecialization a G → EffectiveColumnExchangeModel a G'
def TangentHeightAuxiliaryReduction : Prop := GrowthIterationProperties → LocalAgreementHeightBound → GenericAuxiliaryExistenceForLargePrimes → ∀ a G G', FourPointHypotheses.ForwardStep a G G' → EffectiveColumnExchangeModel a G →
  LaurentFrameAuxiliaryBound a G → TangentHeightAuxiliaryBound a G'
def TowerExponentReduction : Prop := GrowthIterationProperties → TranslationBoundOfSmallAuxPolynomial → (∀ a, TangentHeightAuxiliaryBound a (baseGrowth a)^[9 ^ 8]) → TowerExponentBound

end ArithmeticCore.One
