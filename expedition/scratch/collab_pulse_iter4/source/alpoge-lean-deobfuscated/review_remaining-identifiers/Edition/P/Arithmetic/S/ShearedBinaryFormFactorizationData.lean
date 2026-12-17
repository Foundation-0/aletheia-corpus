/- Reading edition
Defines integral data for a sheared binary form, including its evaluation, factorization,
Bézout identities, size conditions and associated constraint variables.
-/

import P.Arithmetic.S.SquarefreeFormFactorizationStatements
import P.Arithmetic.A.AbcHeightStatementsAndReductions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.F
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def shearPoly {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def factorizationConstant (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + cubicDegreeBound2 d

structure ShearedFormData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  scaleInt : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  intCoeff2 : ℤ
  combined_hypotheses : 𝓞 F
  bezoutFirst : 𝓞 F
  bezoutSecond : 𝓞 F
  denInt : ℤ
  baseInt : 𝓞 F
  leftPoly : Polynomial (𝓞 F)
  rightPoly : Polynomial (𝓞 F)

namespace ShearedFormData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def tripleForm (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := shearPoly (R.shift : 𝓞 F) G

def value2 (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := evalBinaryForm (R.tripleForm G) R.num R.den

def reducedPartPowerProduct (R : ShearedFormData F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure Good (R : ShearedFormData F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  numEq : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  controlled_approx_of_same_point : R.zeta * R.beta = R.scaleInt
  split : (R.intCoeff2 : 𝓞 F) * R.value2 G = (∏ j, R.part j ^ ex r j) * R.combined_hypotheses
  exists_bounded_integral_representative : R.bezoutFirst * R.num + R.bezoutSecond * R.den = R.denInt
  additional_joint_input_proof : R.leftPoly * dehomogenizeAtFirstOne (R.tripleForm G) + R.rightPoly * Polynomial.derivative (dehomogenizeAtFirstOne (R.tripleForm G)) =
    Polynomial.C R.baseInt
  hDenom6 : R.den ≠ 0
  ySpec : R.value2 G ≠ 0
  nonzero3 : R.scaleInt ≠ 0 ∧ R.intCoeff2 ≠ 0 ∧ R.denInt ≠ 0 ∧ R.baseInt ≠ 0
  aeval_lead_ne_zero : evalBinaryForm (R.tripleForm G) 0 1 ≠ 0
  baseData20 : (R.tripleForm G).IsHomogeneous q
  coeff : ∀ i, logHouse ((R.tripleForm G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  logHeightLe : logHouse R.baseInt ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  placeBound2 : ∀ w : InfinitePlace F, StatementData.ht ((a : F) / b) - Module.finrank ℚ F * onePlusLogAbsDiscriminant F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  numLogLe : logHouse R.num ≤ StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F + Real.log (Module.finrank ℚ F + q + 1)
  denLogLe : logHouse R.den ≤ StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F
  gcdLogLe : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * onePlusLogAbsDiscriminant F
  hLogScaleLe : Real.log |(R.scaleInt : ℝ)| ≤ Module.finrank ℚ F * onePlusLogAbsDiscriminant F
  zetaLogLe : logHouse (R.value2 G * R.zeta ^ r) ≤ logNorm2 (R.value2 G) / Module.finrank ℚ F + r * onePlusLogAbsDiscriminant F
  betaLogLe2 : logHouse R.beta ≤ (logHouse (R.value2 G) - logNorm2 (R.value2 G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * onePlusLogAbsDiscriminant F
  absLogLe : Real.log |(R.intCoeff2 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * onePlusLogAbsDiscriminant F
  monomialBound : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    logHouse (∏ j, R.part j ^ k j) ≤ logHouse (R.value2 G) + (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F
  radicalLower : (1 - 2 / (r : ℝ)) * logNorm2 (R.value2 G) - logRadical (Ideal.span {R.value2 G}) ≤ logNorm2 R.reducedPartPowerProduct
  radical : logRadical (Ideal.span {R.value2 G}) ≤
    Module.finrank ℚ F * normalizedValuationLoss q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  denIntLogLe : Real.log |(R.denInt : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + cubicDegreeBound2 (Module.finrank ℚ F) * onePlusLogAbsDiscriminant F
  auxLogLe : logHouse R.bezoutFirst ≤ Module.finrank ℚ F * logHouse R.den + cubicDegreeBound2 (Module.finrank ℚ F) * onePlusLogAbsDiscriminant F

def constraintValues (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : Constraint r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.value2 G * R.zeta ^ r, R.zeta, R.combined_hypotheses, R.num ^ K' * R.reducedPartPowerProduct, R.bezoutFirst,
    R.bezoutSecond] R.part

def scaledLeadingCoefficient (R : ShearedFormData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := evalBinaryForm (R.tripleForm G) 0 1 * R.baseInt

end ShearedFormData

end ArithmeticCore.Gadget
