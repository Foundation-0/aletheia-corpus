import AbcConjecture.NumberFields.BinaryForm.Certificate.Assembly
import AbcConjecture.NumberFields.BinaryForm.Certificate.GenericPointImage
import AbcConjecture.NumberFields.BinaryForm.Certificate.LineExponent
import AbcConjecture.NumberFields.BinaryForm.Certificate.NormedTotalDegree
import AbcConjecture.NumberFields.BinaryForm.Certificate.AuxiliaryPolynomialClass
import AbcConjecture.NumberFields.BinaryForm.Certificate.ClassDerivatives
import AbcConjecture.NumberFields.BinaryForm.Certificate.ClassIsobaric
import AbcConjecture.NumberFields.BinaryForm.Certificate.CertificateOfClass
import AbcConjecture.NumberFields.BinaryForm.Certificate.CountInequalities
import AbcConjecture.NumberFields.BinaryForm.Certificate.BoundsComputable
import AbcConjecture.NumberFields.Effective.Certificate.Count
import AbcConjecture.NumberFields.Effective.Certificate.AuxiliaryPolynomial
import AbcConjecture.NumberFields.Elimination.Main

namespace AbcNumberFields.BinaryForm.Cert

theorem elimBound_pow (m N : ℕ) (hN : 2 * m + 3 ≤ N) : ElimBound m N ((N + 1) ^ (4 * m + 2)) := by
  have le : Elimination.elimBound 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := Elimination.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem rootCertificateWith_holds (q : ℕ) : RootCertificateWith q (certificateShift q) (certificateDepth q) (certificateDegree q) :=
  rootCertificateWith_of_stages (classOfAux (lineExponent framePointMap) degOneWeight) (certOfClass classDeriv classIsobaric)
    (fun q l => AbcNumberFields.E.Cert.CertificateElimination.auxOf 2 q _ _ l
      (AbcNumberFields.E.Cert.CertificateElimination.countOf 2 (q + 1) (massExp q) (massExp' q) (countNumerals q).1 (countNumerals q).2 l))
    elimBound_pow q

theorem certificateDepth_computable (q : ℕ) : Computable (certificateDepth q) := (boundsComputable q).1

theorem certificateDegree_computable (q : ℕ) : Computable (certificateDegree q) := (boundsComputable q).2

theorem rootCertificateWith_three :
    Computable (certificateDepth 3) ∧ Computable (certificateDegree 3) ∧ RootCertificateWith 3 (certificateShift 3) (certificateDepth 3) (certificateDegree 3) :=
  ⟨certificateDepth_computable 3, certificateDegree_computable 3, rootCertificateWith_holds 3⟩

end AbcNumberFields.BinaryForm.Cert
