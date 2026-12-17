/- Reading edition
Restates the power-sum polynomial, auxiliary block, height transfer and
perturbation-family statements of the Witt-vector transfer certificate, each parameterised
by a growth function that bounds the sizes involved.
-/

import P.Vojta.D.DegreeOneHeightAlgebraicityInputs
import P.Vojta.T.TeichmullerClearingAndRootSummation
import P.Vojta.T.TowerWittPolynomialsAndSelectedLogs

section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.Finite2
  ArithmeticCore.V.Lifts3
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial QuantitativeInputs)
open ArithmeticCore.UniformSelection.Approximation3 (ChartTree)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def RootDerivativePowerSumBound : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded2 (G (N + E)) τ ∧
    RepresentsLossWeightPowerSum E τ

def LevelDownwardClosureBound : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 → Bounded2 g τ →
    ∃ ℬ, periodRepresentationBound (G g) ℬ ∧ IsTrivialReduction 𝒜 M τ ℬ

def PeriodTransferOfLevelDownwardClosure : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.Unramified2 I → RepresentsLossWeightPowerSum E τ → IsTrivialReduction 𝒜 M τ ℬ →
    PeriodSmallAuxPolynomialBound ℬ I d e δ C r ρ → PeriodSmallAuxPolynomialBound 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def WittCoordinatePerturbationBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : ImportedModel γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ImportedModelSize g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → VanishesOnIdeal I c → ∃ ρ :
        CoordinateFamily p Φ (CoordPolynomial (WittCoordinatePolynomial K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : CoordinateFamily p (Fin s) A) (Θ : WittVector p A)
          (v : CoordinateFamily p Φ A),
        IsPoint2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : WittMultiIndex fun _ : Fin s => n, t ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (thetaBase2 : WittVector p A) (v' : CoordinateFamily p Φ A),
          IsPoint2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) thetaBase2 v' ∧ ∀ f,
              WittCoeffAgreement2 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end ArithmeticCore.V.Vojta.TransferCertificate
