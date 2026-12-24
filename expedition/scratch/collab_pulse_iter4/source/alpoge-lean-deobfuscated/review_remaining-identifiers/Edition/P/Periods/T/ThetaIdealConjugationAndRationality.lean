/- Reading edition
Formulates base change and conjugation conditions for theta relation ideals together with
rationality of constant functions, and defines phase-corrected theta evaluations.
-/

import P.AdditionalResults.U.UpperBranchTriadAggregator
import P.Periods.P.PeriodLatticeClassificationPredicates
import P.Periods.T.ThetaJetFramesAndReducedPeriods

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

def ThetaRelationIdealDescends (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
    isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (thetaRelationIdeal L i τ M) = thetaRelationIdeal ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
        (ε : ThetaCharacteristic g M → ℂ) (κ : ℂ), sourceSiegel τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          thetaRelationIdeal L i τ M = thetaRelationIdeal2 L s τ' M σ ε ∧
          (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y)

def levelBound5 (g : ℕ) : ℕ := reductionConstant g * twiceFactorialPeriodBound g

def ThetaIdealAndConstantRationality : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, levelBound5 g ∣ M → ThetaRelationIdealDescends g M ∧ constantFunctionsRational g M hM

variable {g : ℕ}

noncomputable def phaseCorrectedThetaValue (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (hcLe2 (scaledShiftPoint M l).1 ⬝ᵥ hcLe2 (scaledShiftPoint M l).2) * weightedThetaSeries4 true Ω z (scaledShiftPoint M l) (.inl (.inl true))

noncomputable def scaledPhaseCorrectedTheta (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : ThetaCharacteristic g M) : ℂ :=
  phaseCorrectedThetaValue M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end PeriodLatticeRealization
