/- Reading edition
Combines mass gap, matrix, size, elimination and lifting hypotheses to construct a
certificate family with computable base and auxiliary degree bounds.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialCriteriaPart2
import P.Arithmetic.C.ComputableQuadraticGrowthBoundsPart2

namespace ArithmeticCore.E.LocalCertificateExistence

theorem growth_certificate_family (h1 : UniformPowerFourMassGap) (h2 : MatrixAuxiliaryOfMassGap) (h3 : SizeBoundedOfMatrixAuxiliary) (h4 : IteratedQuadraticFrobeniusLiftBound) (h5 : AuxiliaryOfSizeBoundAndLift) :
    CertificateFamily mul_integer_log_height_zero_le2 basePowerFourBound auxiliaryDegreeBound := by
  intro l
  have hc : WeightedMassGap 2 4 growthBound5 (basePowerFourBound l) l := h1 2 4 baseOffset growthScale (by norm_num [baseOffset]) (by norm_num [baseOffset, growthScale]) l
  exact h5 (growthBound5 + 2) (basePowerFourBound l) l _ (h3 growthBound5 (basePowerFourBound l) l (h2 2 3 growthBound5 (basePowerFourBound l) l hc)) (h4 _ _)

theorem exists_computable_growth_certificate (h1 : UniformPowerFourMassGap) (h2 : MatrixAuxiliaryOfMassGap) (h3 : SizeBoundedOfMatrixAuxiliary) (h4 : IteratedQuadraticFrobeniusLiftBound) (h5 : AuxiliaryOfSizeBoundAndLift) : ComputableAuxiliaryCertificates :=
  ⟨mul_integer_log_height_zero_le2, basePowerFourBound, auxiliaryDegreeBound, computable_basePowerFourBound, computable_auxiliaryDegreeBound, growth_certificate_family h1 h2 h3 h4 h5⟩

end ArithmeticCore.E.LocalCertificateExistence
