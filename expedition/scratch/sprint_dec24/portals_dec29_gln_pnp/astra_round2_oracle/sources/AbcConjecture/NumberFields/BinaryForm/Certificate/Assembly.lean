module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.AuxiliaryPolynomialStatement
public import AbcConjecture.NumberFields.BinaryForm.Certificate.ClassStatement

@[expose] public section

namespace AbcNumberFields.BinaryForm.Cert

theorem rootCertificateWith_of_stages (hA : ClassOfAux) (hC : CertificateOfClassNonzero)
    (hAux : ∀ q l : ℕ, AuxExists 2 q (auxConst q) (certificateDepth q l) l)
    (hElim : ∀ m N : ℕ, 2 * m + 3 ≤ N → ElimBound m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    RootCertificateWith q (certificateShift q) (certificateDepth q) (certificateDegree q) := fun l =>
  hC q (auxConst q + 2) (certificateDepth q l) l (certificateDegree q l) (hA q (auxConst q) (certificateDepth q l) l (hAux q l))
    (hElim _ _ (by nlinarith [Nat.zero_le ((certificateDepth q l + 1) ^ 2 * (l + auxConst q))]))

end AbcNumberFields.BinaryForm.Cert
