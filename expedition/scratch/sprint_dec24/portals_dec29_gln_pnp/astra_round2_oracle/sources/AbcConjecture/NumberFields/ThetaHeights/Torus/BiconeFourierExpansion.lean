module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.Bicone
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

def biconeZCoefficient {g : ℕ} (M : ℕ) (f : (Fin g → ℂ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
    f (fun i => (M : ℂ) * x i) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ∑ i, (m i : ℂ) * x i)

def biconeSlice (M : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) : (Fin g → ℂ) → ℂ :=
  fun z => aeval (biconePoint M τ z) G

def biconeCoefficients (M l : ℕ) {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    (Fin g → Fin (l * M ^ 2)) → ℂ :=
  fun a => biconeZCoefficient M (biconeSlice M τ G) fun i => ((a i : ℕ) : ℤ)

def BiconeZCoefficients : Prop :=
  ∀ (g M j l : ℕ) (G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → 1 ≤ l →
    G.IsWeightedHomogeneous (biconeBidegree g M) (j, l) → Siegel τ →
    biconeCoefficients M l τ G = 0 → biconeSlice M τ G = 0

def BiconeCoefficientDimension : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ j l : ℕ, 1 ≤ l →
    ∀ s : Finset (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (biconeBidegree g M) (j, l)) →
      LinearIndependent ℂ (fun G : s =>
        fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => biconeCoefficients M l τ.1 G.1) →
      (s.card : ℝ) ≤ K * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g)

def BiconeDimensionBoundOf : Prop :=
  SiegelDimensionBound → BiconeZCoefficients → BiconeCoefficientDimension → BiconeDimensionBound

end AbcNumberFields.ThetaHeights
