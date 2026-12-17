/- Reading edition
Defines quantitative conditions for polynomial quotient substitution, vanishing transfer,
linear system solutions, universal box expressions, counting, and selection of independent
rows.
-/

import P.ExplicitBounds.C.ColumnExchangeTransferCertificateData

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds
open Fintype (card)

def QuotientSubstitutionBound : Prop := PolynomialBoundProperties →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize2 e w (q f)) → Bounded2 g P →
      Bounded2 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize2 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def QuotientVanishingTransfer : Prop := PolynomialBoundProperties →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  PreservesBoundedRelations (2 * (g + 1) * (card Ψ * e + 1)) y w → PreservesBoundedRelations g (Sum.elim y q) (Sum.elim w q')

def CramerQuotientBound : Prop := PolynomialBoundProperties → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded2 g (M i j)) →
  (∀ i, Bounded2 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSize2 ((card ι + 1) * (g + card ι + 1)) w (y j)

def EntriesHaveBoundedQuotSize : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalTangentSystem σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.IsBounded3 g →
      𝓛.FieldInequalityAt x V A →
  ∀ l, (∀ i, QuotOfSize2 (detQuotSizeBound (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, QuotOfSize2 (detQuotSizeBound (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def BoxExpressionNaturality : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : GaussianRayAgreement σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : ColumnExchange (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.leadCoordinate (z.map f) i = f (κ.leadCoordinate z i)) ∧ κ.base_proof (z.map f) = f (κ.base_proof z) ∧
    (∀ i, κ.chartCoordinate (z.map f) i = Prod.map f (Prod.map f id) (κ.chartCoordinate z i)) ∧
    κ.scaledQuotientTuple (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.scaledQuotientTuple z D W l')

def UniversalBoxPolynomialBounds : Prop := PolynomialBoundProperties → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : GaussianRayAgreement σ s s' r), s' ≤ card σ → κ.isAdmissibleKind W →
  let z := universalTransferData (σ ⊕ Fin r) s s' r'
  let b := auxDegreeBound2 (card σ + r) W D l'
  (∀ i, Bounded2 b (κ.leadCoordinate z i)) ∧ Bounded2 b (κ.base_proof z) ∧
    (∀ i, Bounded2 b (κ.chartCoordinate z i).1 ∧ Bounded2 b (κ.chartCoordinate z i).2.1) ∧
    Bounded2 b (κ.scaledQuotientTuple z D W l').1 ∧ Bounded2 b (κ.scaledQuotientTuple z D W l').2.1

def BoundedAgreementCount : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : GaussianRayAgreement σ s s' r | κ.isAdmissibleKind W}.Finite ∧
    Set.ncard {κ : GaussianRayAgreement σ s s' r | κ.isAdmissibleKind W} ≤ countingBound2 (card σ + r) s' W

def NonsingularRowSelection : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ)
    (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def TangentBoundFromCramer : Prop := PolynomialBoundProperties → CramerQuotientBound → EntriesHaveBoundedQuotSize

end ArithBounds.ProjectiveEstimates.TransferCertificate
