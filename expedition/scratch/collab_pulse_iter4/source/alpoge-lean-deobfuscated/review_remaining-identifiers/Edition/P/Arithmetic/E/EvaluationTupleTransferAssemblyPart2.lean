/- Reading edition
Defines evaluation tuples, lifted equations and explicit complexity bounds, then states
how regularity, counting and specialization estimates combine into a transfer reduction.
-/

module
public import P.Arithmetic.A.AdmissibleNamedPointTransferPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One ArithmeticCore.V.WittConstruction
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

def agreementSizeBound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (agreementCountBound N s' W + 1)

def certificateHeightBound (N g W D l' : ℕ) : ℕ :=
  100 * (boxPolynomialSizeBound N W D l' + liftedSizeBound2 N g + 3) * (N + 1) ^ 2 * (liftedSizeBound2 N g + g + 2)

def reducedMasterBound (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def requiredCoordinateValues {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : RationalPolynomialData σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := normalizedColumnExchange ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = boxCoord z k) ∨ y = aeval x (jacobian5 fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else evaluationHom2 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 z W ∧ (y = κ.base_proof z ∨ (∃ i, y = κ.leadingMinor z i) ∨
      y = (κ.coordinateProductMinorRatioTuple z D W l').1 / (κ.coordinateProductMinorRatioTuple z D W l').2.1 ∨ ∃ i, y = (κ.systemVarData z i).1 / (κ.systemVarData z i).2.1))}

def combinedRelations {σ : Type} {r : ℕ} (𝓛 : RationalPolynomialData σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def RequiredCoordinateBounds : Prop := PolynomialBoundProperties → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : RationalPolynomialData σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize2 g (Sum.elim c' x) (ν b l)) →
  let P := requiredCoordinateValues 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ agreementSizeBound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize2 (certificateHeightBound (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def LiftedEquationsBoundedAndRegular : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A → (∀ i, Bounded2 g (combinedRelations 𝓛 γ' i)) ∧
    IsRegularSystemAt (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (combinedRelations 𝓛 γ' i)) x

def ModelTransferOfBoundedVanishing : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : RationalPolynomialData σ r) (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (𝓜 : ImportedModel γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (varEmbed : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), ModelRelationsHold 𝓜 I → q ∘ co = x →
  CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evaluationHom2 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    evaluationHom2 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = evaluationHom2 (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), VanishesOnIdeal I c → IsPoint2 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (evaluationHom2 (c ∘ varEmbed) (v ∘ co) (den f)) ∧
      v (sym f) * evaluationHom2 (c ∘ varEmbed) (v ∘ co) (den f) = evaluationHom2 (c ∘ varEmbed) (v ∘ co) (num f)) →
    (∀ h, Bounded2 (2 * (transferPolynomialSizeBound (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      evaluationHom2 (Sum.elim 𝓛.c c') x h = 0 → evaluationHom2 (c ∘ varEmbed) (v ∘ co) h = 0) →
    𝒩.SizeParams 𝓛 δ D W l' (c ∘ varEmbed ∘ Sum.inl) T v

def ReducedTransferComplexityGrowth : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + agreementSizeBound N s' W ≤ reducedMasterBound a g ∧ certificateHeightBound N g W D l' ≤ reducedMasterBound a g ∧
    2 * (transferPolynomialSizeBound N g W D l' + 1) * (agreementSizeBound N s' W * certificateHeightBound N g W D l' + 1) ≤ reducedMasterBound a g ∧
    agreementCountBound N s' W + 3 * (N + 1) ^ 2 + 4 ≤ reducedMasterBound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ reducedMasterBound a g ∧
    reducedMasterBound a g ≤ baseGrowth a g

def RequiredCoordinateBoundsReduction : Prop := ImplicitDerivativeQuotientBound → QuotientOfSizeTransfer → CertificateMapCompatibility → CertificateSizeBounds → AdmissibleFiniteness →
  RequiredCoordinateBounds
def ModelTransferReduction : Prop := PolynomialBoundProperties → BoundedVanishingExtension → EquationsAndJacobianTransfer → TangentAndSpanTransfer → ChartClassValueTransfer → CertificateMapCompatibility →
  ModelTransferOfBoundedVanishing
def TransferFromReducedGrowth : Prop := LiftedEquationsBoundedAndRegular → RequiredCoordinateBounds → ExistsNonzeroMinorOfSpanningRows → AdmissibleFiniteness → ModelTransferOfBoundedVanishing → ReducedTransferComplexityGrowth →
  ColumnExchangeModelReduction

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
