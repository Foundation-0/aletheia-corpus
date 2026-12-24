/- Reading edition
Defines admissible named points, evaluation tuples and the propositions connecting tangent
bounds, row selection, regularity and specialization through bounded polynomial vanishing.
-/

import P.Arithmetic.T.TransferMasterGrowthBoundPart2
import P.Arithmetic.T.TangentSystemHeightReductionsPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One ArithmeticCore.V.WittConstruction
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

def ImplicitDerivativeQuotientBound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize2 (liftedSizeBound2 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize2 (liftedSizeBound2 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def ExistsNonzeroMinorOfSpanningRows : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def ImplicitDerivativeBoundReduction : Prop := PolynomialBoundProperties → BoundedLinearSystemSolution → ImplicitDerivativeQuotientBound

structure CoordinateTransferData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.Size2 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : IsTangentFrameAt 𝓛 c₀ x V A
  normal : ∀ b, IsTangentVectorAt 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = normalizedColumnExchange 𝒩.ε x V A ν
  named : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (jacobian5 fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else evaluationHom2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((normalizedColumnExchange 𝒩.ε x V A ν).A (.inl i))
    ((normalizedColumnExchange 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartCondition : ∀ f, (𝒩.chart2 f).IsAdmissible12 W
  chartValuesRepresented : ∀ f, (∃ p, q (nm p) = (𝒩.chart2 f).base_proof (normalizedColumnExchange 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chart2 f).leadingMinor (normalizedColumnExchange 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  chartRelations : ∀ f, RepresentsDifferenceQuotient q (𝒩.chart2 f).real (some (𝒩.classes.β f))
      ((𝒩.chart2 f).coordinateProductMinorRatioTuple (normalizedColumnExchange 𝒩.ε x V A ν) D W l') ∧
    ∀ i, RepresentsDifferenceQuotient q (𝒩.chart2 f).real (𝒩.classes.z f i) ((𝒩.chart2 f).systemVarData (normalizedColumnExchange 𝒩.ε x V A ν) i)

def EquationsAndJacobianTransfer : Prop := PolynomialBoundProperties → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  CoordinateTransferData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evaluationHom2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (jacobian5 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evaluationHom2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evaluationHom2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def TangentAndSpanTransfer : Prop := PolynomialBoundProperties → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  CoordinateTransferData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, evaluationHom2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evaluationHom2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def ChartClassValueTransfer : Prop := PolynomialBoundProperties → CertificateMapCompatibility → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  CoordinateTransferData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chart2 f).Regular2 z W ∧ RepresentsDifferenceQuotient v (𝒩.chart2 f).real (some (𝒩.classes.β f)) ((𝒩.chart2 f).coordinateProductMinorRatioTuple z D W l') ∧
    ∀ i, RepresentsDifferenceQuotient v (𝒩.chart2 f).real (𝒩.classes.z f i) ((𝒩.chart2 f).systemVarData z i)

def requiredCoordinateValues {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := normalizedColumnExchange ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = boxCoord z k) ∨ y = aeval x (jacobian5 fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evaluationHom2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 z W ∧ (y = κ.base_proof z ∨ (∃ i, y = κ.leadingMinor z i) ∨
      y = (κ.coordinateProductMinorRatioTuple z D W l').1 / (κ.coordinateProductMinorRatioTuple z D W l').2.1 ∨ ∃ i, y = (κ.systemVarData z i).1 / (κ.systemVarData z i).2.1))}

def RequiredCoordinateBounds : Prop := PolynomialBoundProperties → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  let P := requiredCoordinateValues 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ agreementSizeBound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def LiftedEquationsBoundedAndRegular : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.Size2 g → IsTangentFrameAt 𝓛 c₀ x V A → (∀ i, Bounded2 g (combinedRelations 𝓛 γ' i)) ∧
    IsRegularSystemAt (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (combinedRelations 𝓛 γ' i)) x

def ModelTransferOfBoundedVanishing : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : RationalPolynomialData σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (𝓜 : ImportedModel γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (varEmbed : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), ModelRelationsHold 𝓜 I → q ∘ co = x →
  CoordinateTransferData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evaluationHom2 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    evaluationHom2 (Sum.elim c₀ c') x (den f) * q (sym f) = evaluationHom2 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), VanishesOnIdeal I c → IsPoint2 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evaluationHom2 (c ∘ varEmbed) (v ∘ co) (den f)) ∧
      v (sym f) * evaluationHom2 (c ∘ varEmbed) (v ∘ co) (den f) = evaluationHom2 (c ∘ varEmbed) (v ∘ co) (num f)) →
    (∀ h, Bounded2 (2 * (transferPolynomialSizeBound (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evaluationHom2 (Sum.elim c₀ c') x h = 0 → evaluationHom2 (c ∘ varEmbed) (v ∘ co) h = 0) →
    𝒩.SizeParams 𝓛 δ D W l' (c ∘ varEmbed ∘ Sum.inl) T v

def RequiredCoordinateBoundsReduction : Prop := ImplicitDerivativeQuotientBound → QuotientOfSizeTransfer → CertificateMapCompatibility → CertificateSizeBounds → AdmissibleFiniteness →
  RequiredCoordinateBounds

def ModelTransferReduction : Prop := PolynomialBoundProperties → BoundedVanishingExtension → EquationsAndJacobianTransfer → TangentAndSpanTransfer → ChartClassValueTransfer → CertificateMapCompatibility →
  ModelTransferOfBoundedVanishing

def ColumnExchangeModelConstructionReduction : Prop := LiftedEquationsBoundedAndRegular → RequiredCoordinateBounds → ExistsNonzeroMinorOfSpanningRows → AdmissibleFiniteness → ModelTransferOfBoundedVanishing → ExplicitBoundGate →
  ColumnExchangeModelReduction

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
