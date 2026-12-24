/- Reading edition
Defines propositions asserting, for suitable data, uniform constants bounding modular
quotients and the algebraic dependence of normalized modular forms on theta coordinates
via homogeneous polynomial relations of controlled degree.
-/

import P.PureShimura.T.ThetaPeriodMapFrameworkStatements

set_option autoImplicit false
namespace PureShimura2.SubdataAndModularForms.U
open W (isIrreducibleDatum AdmissibleExtension)
def uniformDegreeBoundStatement : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∀ D₀ n q p b c₁, isIrreducibleDatum D₀ → HasNonscalarAdjointCommutant D₀ → 0 < b → 0 < p → choices g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι B B → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → d ≤ B →
    SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → TransformationBound D τ M p b 𝒥 Γ B c₁ → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def thetaAlgebraicityStatement : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∀ (D : Datum2) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → isIrreducibleDatum D → ApproximableFamily (g := g) D 1 r τ B q →
  thetaChar D 1 τ p b 𝒥 → choices g M b → GradingRep D Γ Y → SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → let z := fun y => Siegel2.thetaConstantAtLevel (M * (3 * d)) (τ y)
  HasSmoothConeCharts D.X z (W.domainComplexDimension D) ∧ ∀ k f, coefficientSpace D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end PureShimura2.SubdataAndModularForms.U
