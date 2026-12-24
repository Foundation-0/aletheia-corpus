/- Reading edition
Defines the hypothesis package linking a bounded point, its normal vectors and named
rational values, and states transfer properties for equations, tangent spaces and chart
data under specialization to units.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds
open Fintype (card)

structure AdmissibleNamedPoint {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalTangentSystem σ r)
    (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.IsBounded3 g
  degree : ∀ i, (DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.FieldInequalityAt x V A
  normal : ∀ b, 𝓛.isTangentVector x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = normalizedColumns 𝒩.ε x V A ν
  named : ∀ k φ, transferDataCoords 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (dependentJacobianDet fun i => DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else evalParamsAndVars 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((normalizedColumns 𝒩.ε x V A ν).A (.inl i))
    ((normalizedColumns 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartCondition : ∀ f, (𝒩.chart2 f).isAdmissibleKind W
  chartValuesRepresented : ∀ f, (∃ p, q (nm p) = (𝒩.chart2 f).base_proof (normalizedColumns 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chart2 f).leadCoordinate (normalizedColumns 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  chartRelations : ∀ f, matchesClassValue q (𝒩.chart2 f).real (some (𝒩.classes.β f))
      ((𝒩.chart2 f).scaledQuotientTuple (normalizedColumns 𝒩.ε x V A ν) D W l') ∧
    ∀ i, matchesClassValue q (𝒩.chart2 f).real (𝒩.classes.z f i)
        ((𝒩.chart2 f).chartCoordinate (normalizedColumns 𝒩.ε x V A ν) i)

def SpecializedEquationTransfer : Prop := PolynomialBoundProperties →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalTangentSystem σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  AdmissibleNamedPoint 𝓛 𝒩 δ g W D l' x V A ν q nm →
  PreservesBoundedRelations (combinedDegreeBound3 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, evalParamsAndVars c z.x (𝓛.ρ i) = 0 ∧ (DifferentialSpecialization.RationalExtensions.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (dependentJacobianDet fun i => DifferentialSpecialization.RationalExtensions.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, evalParamsAndVars c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalParamsAndVars c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def NormalizedTangentTransfer : Prop := PolynomialBoundProperties → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalTangentSystem σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  AdmissibleNamedPoint 𝓛 𝒩 δ g W D l' x V A ν q nm →
  PreservesBoundedRelations (combinedDegreeBound3 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      evalParamsAndVars c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          evalParamsAndVars c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def BoxRatioTransfer : Prop := PolynomialBoundProperties → BoxExpressionNaturality →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : RationalTangentSystem σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  AdmissibleNamedPoint 𝓛 𝒩 δ g W D l' x V A ν q nm →
  PreservesBoundedRelations (combinedDegreeBound3 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chart2 f).Regular2 z W ∧ matchesClassValue v (𝒩.chart2 f).real (some (𝒩.classes.β f))
    ((𝒩.chart2 f).scaledQuotientTuple z D W l') ∧ ∀ i, matchesClassValue v (𝒩.chart2 f).real (𝒩.classes.z f i)
        ((𝒩.chart2 f).chartCoordinate z i)

end ArithBounds.ProjectiveEstimates.TransferCertificate
