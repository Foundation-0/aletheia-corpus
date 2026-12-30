module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

def biconeChart (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  biconeScaled M (siegelChart τ w.1) w.2.1 w.2.2.1 w.2.2.2

def GraphPresentationAtSmoothPoint : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : GraphData ι d), 𝒢.IsPresentation P h ∧ eval (𝒢.coords p) 𝒢.disc ≠ 0

def BiconeChartImmersion : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : SiegelIndex g → ℂ, ‖t‖ < ε → Siegel (siegelChart τ t)) ∧
      ContDiffOn ℂ 1 (biconeChart M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (biconeChart M τ) (0, z₀, 1, 1))

def BiconeChartCoversNear : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, thetaFunction M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (SiegelIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (biconeValue M τ z₀),
          zeroLocus ℂ (thetaBiconeIdeal g M) ∩ O ⊆ biconeChart M τ '' U

def BiconeChartImmersionOf : Prop :=
  FrameJacobianNonvanishing → ZJacobianNonvanishing → ThetaFunctionSmooth → BiconeChartImmersion

def GraphPresentationAtPointOf : Prop :=
  ThetaChiNonvanishing → BiconeIdealPrime → BiconeChartImmersion → BiconeChartCoversNear →
    GraphPresentationAtSmoothPoint → GraphPresentationAtPoint

end AbcNumberFields.ThetaHeights
