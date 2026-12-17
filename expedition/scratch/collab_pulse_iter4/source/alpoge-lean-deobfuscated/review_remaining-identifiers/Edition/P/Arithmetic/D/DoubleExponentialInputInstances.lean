/- Reading edition
Proves generation of the field by Jacobian ratios at level n
↦ 2^(2^(n+12)) under the ratio-field hypotheses. Deduces the
general, special and hyperbolic logarithmic height bounds.
-/

import P.Arithmetic.I.InputBoundConsequences
import P.Arithmetic.U.UniformPointsCertificateWiring

namespace ArithmeticCore.DoubleExpInput

theorem input_bound_double_exp : JacobianRatioFieldGenerationBound fun n => 2 ^ 2 ^ (n + 12) := fun n k K _ _ _ _ z D a b c d μ T e f =>
  (CertificateWiring.derivation_filtration_generates_field : UniformPoints2.CertificateWiring.ControlledRatioFieldGeneration) n k K z D a b c d μ T e f _ le_rfl

theorem importedLogarithmicGeneralBound : ImportedGeneralCase := (cases_of_input_bound input_bound_double_exp).1

theorem importedLogarithmicSpecialBound : ImportedLogarithmicSpecialAck := (cases_of_input_bound input_bound_double_exp).2.1

theorem importedLogarithmicHyperbolicBound : Hyperbolic2 := (cases_of_input_bound input_bound_double_exp).2.2

end ArithmeticCore.DoubleExpInput
