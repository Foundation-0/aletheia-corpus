/- Reading edition
Defines admissible named rational points and conditions transferring specialized
equations, normalized tangent relations, determinant invertibility and box ratios to
commutative rings.
-/

module
public import P.Arithmetic.T.TransferCertificateBoundPrerequisitesPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

structure CoordinateTransferData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r)
    (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) : Prop where
  size : 𝓛.Size2 g
  degree : ∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.FieldInequalityAt x V A
  normal : ∀ b, 𝓛.IsTangentVectorAt x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = normalizedColumnExchange 𝒩.ε x V A ν
  named : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (jacobian5 fun i => subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else evaluationHom2 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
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
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evaluationHom2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (jacobian5 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evaluationHom2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evaluationHom2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def TangentAndSpanTransfer : Prop := PolynomialBoundProperties → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, evaluationHom2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, evaluationHom2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def ChartClassValueTransfer : Prop := PolynomialBoundProperties → CertificateMapCompatibility → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalPolynomialData σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chart2 f).Regular2 z W ∧ RepresentsDifferenceQuotient v (𝒩.chart2 f).real (some (𝒩.classes.β f)) ((𝒩.chart2 f).coordinateProductMinorRatioTuple z D W l') ∧
    ∀ i, RepresentsDifferenceQuotient v (𝒩.chart2 f).real (𝒩.classes.z f i) ((𝒩.chart2 f).systemVarData z i)

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
