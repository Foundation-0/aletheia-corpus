/- Reading edition
Defines primitive element charts, their weighted sums and inverse norm factors, and
uniform height bounds for congruence representatives and simultaneous approximation at
complex embeddings.
-/

import P.Vojta.T.TowerWittPolynomialsAndSelectedLogs
import P.Vojta.P.PolynomialRelationTransfer
import P.Vojta.T.TeichmullerClearingAndRootSummation
import P.Vojta.F.FiniteSupportLogProductFormula
import P.Arithmetic.S.SuperellipticHeightBoundStatement

noncomputable section
namespace ArithmeticCore.GridBoundary
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData V
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

structure GaussianRayAgreement (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  hPrimitive11 : IntermediateField.adjoin E {θ} = ⊤
  hDecomp57 : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace GaussianRayAgreement
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : GaussianRayAgreement E F d z)
def lossWeight (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def derivAtRoot : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def inverseNormProduct (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.lossWeight β N) * Algebra.norm E κ.derivAtRoot ^ M)⁻¹
end GaussianRayAgreement

def NumberFieldApproximationBounds : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)

end ArithmeticCore.GridBoundary
