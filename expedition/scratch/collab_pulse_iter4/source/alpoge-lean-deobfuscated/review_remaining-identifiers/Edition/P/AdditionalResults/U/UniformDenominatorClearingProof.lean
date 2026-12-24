/- Reading edition
Combines frame coordinates, adapted basis properties and étale preservation to prove the
uniform denominator clearing statement for controlled-growth elements.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.U.UniformDenominatorClearing
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations

theorem uniform_denominator_clearing_proof (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) : UniformBounds2.UniformDenominatorClearing := fun N B m =>
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ f ξ => exists_uniform_denominator2 hDualDerivations hAdaptedBasisProps f eta (N := N) (B := B) (m := m) (a := 2 * N * m) rfl rfl ξ⟩

end UniformBounds2.AdaptedBasisValuations
