/- Reading edition
Defines the statement that base-changing the kernel of evaluation at a point to ℂ yields a
prime whose quotient transcendence degree equals the point's transcendence degree over the
coefficient field.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.C

open MvPolynomial
open TorusUnlikelyIntersections (rangeTrDeg)

noncomputable section

def KernelExtensionPrimeTrdeg : Prop :=
  ∀ (n : ℕ) (hK6 : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic hK6 z → z ∈ hK6) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap hK6 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) hK6 →ₐ[hK6] ℂ))).IsPrime ∧
    ModularFiniteness.quotientTranscendenceDegree (Ideal.map (MvPolynomial.map (algebraMap hK6 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) hK6 →ₐ[hK6] ℂ))) = rangeTrDeg hK6 ξ

end

end EffectiveModularRelations.C
