/- Reading edition
States a criterion bounding weighted logarithmic heights of algebraic points in a number
field by coordinate heights plus a growth term times degree and root discriminant, and its
reduction to earlier inputs.
-/

import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix MvPolynomial
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion Indep)
open MixedShimura2.Special2 (logRootDiscriminant2)
open Module (finrank)
open Height (logHeight logHeight₁)
def discLiftingCriterion : Prop := ∀ (k : ComplexSubfield) [NumberField k] (s R a m : ℕ) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (w : Fin s → k) (y : ν → k) (d : Fin s → ν → k) (Q : ν → MvPolynomial (Option (Fin s)) ℤ) (X : ∀ b, κ b → k) (e : β → ℤ),
  ScaleAtLeast65536 R → s + Fintype.card ν + a + m ≤ R →
  (∀ q, HasPermutationExpansion (Q q) R (2 ^ R) ∧ aeval (fun o : Option _ => o.elim (y q) w) (Q q) = 0 ∧
    aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) ≠ 0 ∧
    ∀ c, d c q * aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) +
      aeval (fun o : Option _ => o.elim (y q) w) (pderiv (some c) (Q q)) = 0) →
  Indep w (A 4 R) → (∀ b, X b ≠ 0) →
  (∀ (v : AbsoluteValue k ℝ) (t : ℝ), 0 ≤ t → (∀ p q, v (p + q) ≤ Real.exp t * max (v p) (v q)) → ∃ I : Fin s → ν,
    (of fun i j => d i (I j)).det ≠ 0 ∧ ∑ b, e b * Real.log (⨆ i, v (X b i)) ≤
      a * (Real.log (v (of fun i j => d i (I j)).det) - ∑ j, 2 * Real.posLog (v (y (I j)))) + m * t) →
  ∑ b, e b * logHeight (X b) ≤ ∑ c, logHeight₁ (w c) + A 4 R * finrank ℚ k * (logRootDiscriminant2 k + finrank ℚ k)
def DiscLiftingFromInputs : Prop := ZilberPink3.H.LinearFormsHeightBound (GrowthBounds.slotDegree 20) → algebraicRelationHeightBound → discLiftingCriterion
end PureShimuraBounds2.Z
