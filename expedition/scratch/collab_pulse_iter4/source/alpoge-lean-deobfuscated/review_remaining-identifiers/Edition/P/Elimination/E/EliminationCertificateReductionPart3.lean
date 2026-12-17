/- Reading edition
Derives the certificate reduction from the auxiliary elimination hypothesis using a
parameter estimate at the fourth power of the base.
-/

import P.Elimination.W.WittPolynomialEliminationAssemblyPart2
import P.Arithmetic.U.UniformPowerFourMassEstimatePart2
import P.Arithmetic.W.WittMatrixAuxiliarySpecializationPart2

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem auxiliaryToCertificateFamily_holds : AuxiliaryToCertificateFamily := by
  intro hc l
  have hpc : E.LocalCertificateExistence.NonzeroSizeBoundedExistence (E.LocalCertificateExistence.growthBound5 + 2) (E.LocalCertificateExistence.basePowerFourBound l) l :=
    E.LocalCertificateExistence.Induction2.size_bounded_of_matrix_auxiliary _ _ _ (E.LocalCertificateExistence.Induction2.matrix_auxiliary_of_mass_gap 2 3 _ _ _ (E.LocalCertificateExistence.Induction2.uniform_power_four_mass_gap 2 4 E.LocalCertificateExistence.baseOffset E.LocalCertificateExistence.growthScale
      (by norm_num [E.LocalCertificateExistence.baseOffset]) (by norm_num [E.LocalCertificateExistence.baseOffset, E.LocalCertificateExistence.growthScale]) l))
  refine hc (E.LocalCertificateExistence.growthBound5 + 2) (E.LocalCertificateExistence.basePowerFourBound l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end ArithmeticCore.PolynomialElimination
