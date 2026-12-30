import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.NumberFields.Effective.Certificate.Count
import AbcConjecture.NumberFields.Effective.Certificate.AuxiliaryPolynomial

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

theorem certWithOf : CertificateOfElimination := by
  intro hc l
  have hpc : E.Cert.AuxiliaryElementAt (E.Cert.cA + 2) (E.Cert.mOf l) l :=
    E.Cert.CertificateElimination.auxiliaryElementOf_holds _ _ _ (E.Cert.CertificateElimination.auxOf 2 3 _ _ _ (E.Cert.CertificateElimination.countOf 2 4 E.Cert.bC E.Cert.cC
      (by norm_num [E.Cert.bC]) (by norm_num [E.Cert.bC, E.Cert.cC]) l))
  refine hc (E.Cert.cA + 2) (E.Cert.mOf l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end AbcNumberFields.Elimination
