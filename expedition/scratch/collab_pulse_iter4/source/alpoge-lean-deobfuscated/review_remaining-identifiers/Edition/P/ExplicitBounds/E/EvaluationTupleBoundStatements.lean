/- Reading edition
Defines explicit count and size bounds, the lifted equation family, and the propositions
stating that the evaluation tuple set is finite with bounded size and that specialized
values satisfy size parameters.
-/

import P.ExplicitBounds.N.NamedPointHypotheses

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds
open Fintype (card)

def pointCountBound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (countingBound2 N s' W + 1)

def pointSizeBound (N g W D l' : ℕ) : ℕ :=
  100 * (auxDegreeBound2 N W D l' + detQuotSizeBound N g + 3) * (N + 1) ^ 2 * (detQuotSizeBound N g + g + 2)

def transferValueSet {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalTangentSystem σ r) (ε : Fin s ≃ σ)
    (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := normalizedColumns ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = transferDataCoords z k) ∨ y = aeval x (dependentJacobianDet
      fun i => DifferentialSpecialization.RationalExtensions.subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evalParamsAndVars 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 z W ∧ (y = κ.base_proof z ∨ (∃ i, y = κ.leadCoordinate z i) ∨
      y = (κ.scaledQuotientTuple z D W l').1 / (κ.scaledQuotientTuple z D W l').2.1 ∨ ∃ i, y =
          (κ.chartCoordinate z i).1 / (κ.chartCoordinate z i).2.1))}

def liftedEquations3 {σ : Type} {r : ℕ} (𝓛 : RationalTangentSystem σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def EvaluationTupleBounds : Prop := PolynomialBoundProperties → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : RationalTangentSystem σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.IsBounded3 g → 𝓛.FieldInequalityAt x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  let P := transferValueSet 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ pointCountBound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize2 (pointSizeBound (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def LiftedSystemRegular : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalTangentSystem σ r)
    (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.IsBounded3 g → 𝓛.FieldInequalityAt x V A → (∀ i, Bounded2 g (liftedEquations3 𝓛 γ' i)) ∧
    IsRegularSystemAt (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => DifferentialSpecialization.RationalExtensions.subst (Sum.elim 𝓛.c c') (liftedEquations3 𝓛 γ' i)) x

def SpecializedSizeParams : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : RationalTangentSystem σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (𝓜 :
      Construction6.FrameSpecialization γ
      𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (coeffMap3 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), satisfiesFrameIdentities 𝓜 I → q ∘ co = x →
  AdmissibleNamedPoint 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evalParamsAndVars (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    evalParamsAndVars (Sum.elim 𝓛.c c') x (den f) * q (sym f) = evalParamsAndVars (Sum.elim 𝓛.c c') x (num
        f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), vanishesOnIdeal I
      c →
    WittPerturbations.IsFrameSolution 𝓜 c T Θ v → (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evalParamsAndVars (c ∘ coeffMap3) (v ∘ co) (den f)) ∧
      v (sym f) * evalParamsAndVars (c ∘ coeffMap3) (v ∘ co) (den f) = evalParamsAndVars (c ∘ coeffMap3) (v ∘ co) (num
          f)) →
    (∀ h, Bounded2 (2 * (combinedDegreeBound3 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evalParamsAndVars (Sum.elim 𝓛.c c') x h = 0 → evalParamsAndVars (c ∘ coeffMap3) (v ∘ co) h = 0) →
    𝒩.RealizesAtPoint 𝓛 δ D W l' (c ∘ coeffMap3 ∘ Sum.inl) T v

def RegularBoxQuotientBounds : Prop := EntriesHaveBoundedQuotSize → QuotientSubstitutionBound → BoxExpressionNaturality →
    UniversalBoxPolynomialBounds →
  BoundedAgreementCount → EvaluationTupleBounds
def QuotientSymbolTransfer : Prop := PolynomialBoundProperties → QuotientVanishingTransfer → SpecializedEquationTransfer →
    NormalizedTangentTransfer → BoxRatioTransfer →
  BoxExpressionNaturality → SpecializedSizeParams

end ArithBounds.ProjectiveEstimates.TransferCertificate
