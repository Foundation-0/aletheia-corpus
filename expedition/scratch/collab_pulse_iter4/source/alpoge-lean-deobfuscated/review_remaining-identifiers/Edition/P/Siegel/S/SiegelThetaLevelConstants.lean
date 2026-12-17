/- Reading edition
Defines reduced Siegel domain conditions, explicit level and bound constants, and
properties about theta constants covering reduction, norm bounds, Galois twisting, height
bounds and algebraic relations, and proves that the constants are positive.
-/

import P.Siegel.H.HalfCharacteristicThetaBases
import P.Siegel.G.GaloisReductionDefinitions

set_option autoImplicit false

noncomputable section
namespace Siegel2.N
open Matrix Complex

def isSiegelReduced {g : ℕ} (τ : CoordinateFamily g) : Prop := τ ∈ siegelProof g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def reduce2 (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def SiegelReductionBound2 : Prop := ∀ g, (∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, isSiegelReduced (act2 γ.1 τ)) ∧ ∀ τ : CoordinateFamily g, isSiegelReduced τ → IsReduced3 (1 / reduce2 g) τ

def gaussianSumCost (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def gaussianMomentCost (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def galoisThetaLevel (g : ℕ) : ℕ := 2 * gaussianMomentCost g (reduce2 g) * (2 * gaussianSumCost g (reduce2 g))
def thetaGenerationLevel (g : ℕ) : ℕ := 2 * (4 * g + 3) * reduce2 g ^ 2 + 1
def generatedScoreLowerBound (g : ℕ) : ℕ := ((2 * thetaGenerationLevel g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * thetaGenerationLevel g) ^ 2) ^ g) + 16
def levelConstant2 (g : ℕ) : ℕ := 2 * thetaGenerationLevel g * (generatedScoreLowerBound g).factorial
def admissibleThetaLevel (g n : ℕ) : ℕ := galoisThetaLevel g * levelConstant2 g * gaussianSumCost g n
def exists_scaled_trace_projection (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def ThetaConstantNormBounds (g M n : ℕ) : Prop := ∀ τ : CoordinateFamily g, IsReduced3 (1 / n) τ → (∃ i, 1 / (exists_scaled_trace_projection g n : ℝ) ≤ ‖thetaConstantAtLevel M τ i‖) ∧
  (∀ i, ‖thetaConstantAtLevel M τ i‖ ≤ exists_scaled_trace_projection g n) ∧
  ∀ T ∈ admissibleFamilies g M, ‖∏ i ∈ T, thetaConstantAtLevel M τ i‖ ≤ exists_scaled_trace_projection g n * Real.exp (-(1 / (exists_scaled_trace_projection g n : ℝ) * ∑ i, (τ i i).im))

def ThetaBaseLevelProperty : Prop := ∀ g n M, 0 < n → 0 < M → admissibleThetaLevel g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (admissibleFamilies g M) ∧ ThetaConstantNormBounds g M n

def GaloisThetaTwistProperty : Prop := ∀ g L, 0 < L → galoisThetaLevel g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegelProof g, ∃ τ' ∈ siegelProof g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : SymplecticIndex g → ℤ, σ (exceptionRateNNReal τ fun i => (y i : ℚ) / L) =
      κ * exceptionRateNNReal τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : MatrixFamily g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def ThetaRatioHeightBound2 (level2 : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < level2 g ∧ ∀ M, 0 < M → level2 g ∣ M →
  ∀ (τ : CoordinateFamily g) (k : ThetaAndLieBounds.ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M) (y : LayeredIndex g M → k),
    ThetaAndLieBounds.Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = valueRatio M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def ThetaAlgebraicRelationProperty (level2 : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < level2 g ∧ ∀ M, 0 < M → level2 g ∣ M →
  (∀ f : Option (Option (AnalyticUniformization.archimedeanSum g)) → LayeredIndex g M, ∃ R : MvPolynomial (Option (Option (AnalyticUniformization.archimedeanSum g))) ℤ, R ≠ 0 ∧
    FrobeniusProjectiveFiltration.HasPermutationExpansion R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ siegelProof g, MvPolynomial.aeval (fun o => s * thetaConstantAtLevel M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → LayeredIndex g M) (f : Option (AnalyticUniformization.archimedeanSum g) → LayeredIndex g M), ∃ R : MvPolynomial (Option (Option (AnalyticUniformization.archimedeanSum g))) ℤ, R ≠ 0 ∧
    FrobeniusProjectiveFiltration.HasPermutationExpansion R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ siegelProof g, MvPolynomial.aeval (fun o : Option (Option (AnalyticUniformization.archimedeanSum g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => AnalyticUniformization.thetaGradient τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * thetaConstantAtLevel M τ (f i)) R = 0

theorem siegelConstant_pos (g : ℕ) : 0 < reduce2 g := by unfold reduce2; positivity

theorem galoisThetaLevel_pos (g : ℕ) : 0 < galoisThetaLevel g := by unfold galoisThetaLevel gaussianMomentCost gaussianSumCost; positivity

theorem admissibleThetaLevel_pos (g n : ℕ) : 0 < admissibleThetaLevel g n := by
  have := galoisThetaLevel_pos g
  unfold admissibleThetaLevel levelConstant2 thetaGenerationLevel gaussianSumCost; positivity

end Siegel2.N
