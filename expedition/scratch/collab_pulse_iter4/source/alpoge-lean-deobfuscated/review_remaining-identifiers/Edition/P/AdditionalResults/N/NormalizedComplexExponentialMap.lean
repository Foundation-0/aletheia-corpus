/- Reading edition
Defines evaluation of local scheme sections and specifies surjective additive complex
parametrizations whose section evaluations are holomorphic with identity coordinate
derivative at zero.
-/

import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Hypotheses

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AbelianVarietyArithmetic
open scoped DualNumber Polynomial
variable {K F : ComplexSubfield}
section Neron2

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsNormalizedExponential {X : AbelianVariety3 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ CoordinateFamily X σ) : Prop where
  surj : Function.Surjective u
  holomorphic : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).schemeHom V s) {z | ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).schemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).schemeHom U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end Neron2

variable [NumberField F]
end Hypotheses
