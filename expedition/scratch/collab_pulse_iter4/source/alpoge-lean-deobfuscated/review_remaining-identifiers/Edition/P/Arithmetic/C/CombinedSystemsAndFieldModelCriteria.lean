/- Reading edition
Defines a combined polynomial system and states criteria for regularity, generic lifting,
algebraic size bounds and construction of a differential field model.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

def combinedFreeIndices3 {σ : Type} (ν : Type) (S : SumProductState σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def combinedEquations {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : SumProductState σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def CombinedSystemRegularity : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : SumProductState σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.FieldInequalityAt c (x ∘ .inl) →
    IsRegularSystemAt (combinedFreeIndices3 ν S) (combinedEquations ρ S) (Sum.elim c x)

def CombinedSystemGenericLift : Prop := charZeroPolynomialStatement → JacobianStatement →
    ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : SumProductState σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), IsRegularSystemAt (combinedFreeIndices3 ν S) (combinedEquations ρ S) (Sum.elim c x) → IsRegularSystemAt S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      Specialises2 w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.restrictedCoordinates (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      IsRegularSystemAt (combinedFreeIndices3 ν S) (combinedEquations ρ S) w ∧ IsRegularSystemAt S.U S.H (w ∘ .inl) ∧
          ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def CombinedSystemAlgebraicBounds : Prop := ∀ (G : ℕ → ℕ), Size2.Unramified2 G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : SumProductState σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.Size2 g →
  IsRegularSystemAt (combinedFreeIndices3 ν S) (combinedEquations ρ S) w → IsRegularSystemAt S.U S.H (w ∘ .inl) →
    (∀ j, AlgOfSize2 (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, AlgOfSize2 (G (2 * g)) (S.restrictedCoordinates (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def TranscendenceBasisOverParameters : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def FieldModelOfGenericLift : Prop := DualDerivationsExist → TranscendenceBasisOverParameters → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : SumProductState σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.restrictedCoordinates (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, AlgOfSize2 g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, AlgOfSize2 g₀ (S.restrictedCoordinates (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : DerivationFrame) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized2 g₀ X (S.restrictedCoordinates c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame
