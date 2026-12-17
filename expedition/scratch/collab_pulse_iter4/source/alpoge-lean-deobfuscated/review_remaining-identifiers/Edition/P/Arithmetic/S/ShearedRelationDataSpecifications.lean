/- Reading edition
Defines the required shear, Bézout, relation and height estimates together with
implications assembling these estimates into bounded relation data.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def BoundedShearedCoordinatesExist : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, logHouse (G.coeff i) ≤ B) → b ≠ 0 → evalBinaryForm G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      evalBinaryForm (shearPoly (j : 𝓞 F) G) num den ≠ 0 ∧ evalBinaryForm (shearPoly (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, logHouse ((shearPoly (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, StatementData.ht ((a : F) / b) - finrank ℚ F * onePlusLogAbsDiscriminant F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      logHouse num ≤ StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F + Real.log (finrank ℚ F + q + 1) ∧
      logHouse den ≤ StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * onePlusLogAbsDiscriminant F

def BinaryFormBezoutHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → evalBinaryForm G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, logHouse (G.coeff i) ≤ B') →
    ∃ (resultant4 : 𝓞 F) (u w : Polynomial (𝓞 F)), resultant4 ≠ 0 ∧
      u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C resultant4 ∧
      logHouse resultant4 ≤ 8 * q ^ 2 * (B' + 1)

def ShearedFormDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, logHouse (G.coeff i) ≤ B) → b ≠ 0 → evalBinaryForm G a b ≠ 0 → ∃ R : ShearedFormData F r, R.Good q G a b B

def ShearedConstraintVanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedFormData F r), R.Good q G a b B →
    ∀ i, eval (R.constraintValues G K') (constraintPolynomial (𝓞 F) r K' (R.tripleForm G) R.scaleInt R.intCoeff2 R.denInt i) = 0

def ShearedFormHeightAndNormBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedFormData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b) →
    (∀ i, logHouse ((R.tripleForm G).coeff i) ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)) ∧
    r * integerLogHeight R.scaleInt ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    integerLogHeight R.intCoeff2 ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    integerLogHeight R.denInt ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    logHouse (R.scaledLeadingCoefficient G) ≤ factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    R.num ≠ 0 ∧ R.scaledLeadingCoefficient G ≠ 0 ∧
    logHouse R.num ≤ StatementData.ht ((a : F) / b) + factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    logHouse R.den ≤ StatementData.ht ((a : F) / b) + factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    finrank ℚ F * (StatementData.ht ((a : F) / b) - factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)) ≤
      integerLogHeight (Algebra.norm ℤ R.num)

def ShearedValueAndFactorBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedFormData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b) →
    0 ≤ logNorm2 (R.value2 G) / finrank ℚ F ∧
    logNorm2 (R.value2 G) / finrank ℚ F ≤
      q * StatementData.ht ((a : F) / b) + factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B) ∧
    logHouse R.beta ≤ (q * StatementData.ht ((a : F) / b) - logNorm2 (R.value2 G) / finrank ℚ F +
      factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)) / r ∧
    logHouse (R.value2 G * R.zeta ^ r) ≤
      logNorm2 (R.value2 G) / finrank ℚ F + factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)

def LeadNormLowerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedFormData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b) →
    finrank ℚ F * (K' * (StatementData.ht ((a : F) / b) - factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)) +
      (1 - 2 / (r : ℝ)) * (logNorm2 (R.value2 G) / finrank ℚ F) - normalizedValuationLoss q G a b -
      factorizationConstant (finrank ℚ F) q r * (onePlusLogAbsDiscriminant F + B)) ≤ integerLogHeight (Algebra.norm ℤ (R.num ^ K' * R.reducedPartPowerProduct))

def IndeterminateLogHouseBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedFormData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b) →
    ∀ x, logHouse (R.constraintValues G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * StatementData.ht ((a : F) / b)

def BoundedShearFromCoordinateBounds : Prop :=
  SmallIntegralRepresentatives → InfinitePlaceLowerBound → BoundedGoodShearExists → ShearIdentities → ShearCoeffLogHouseBound → LogHouseNormProperties → BoundedShearedCoordinatesExist
def BinaryBezoutFromUnivariateBounds : Prop := DehomogenizationIdentities → DehomogenizedDegreeAndSeparability → SeparableBezoutHeightBound → BinaryFormBezoutHeightBound
def RelationDataFromShearAndBezout : Prop := BoundedShearedCoordinatesExist → BinaryFormBezoutHeightBound → ShearIdentities → ShearPreservesSquarefree → ProjectiveLossInvariance → ShearLossInvariance →
  PowerBalancingFactors → EvaluationRadicalBound → Split2 → BezoutRelationBound → ShearedFormDataExists
def ValueBoundsFromEvalAndSize : Prop := HomogeneousEvalLogHouseBound → LogHouseNormProperties → ShearedValueAndFactorBounds
def LeadNormBoundFromIntegralSize : Prop := LogHouseNormProperties → LeadNormLowerBound
def IndeterminateBoundsFromEvalAndSize : Prop := HomogeneousEvalLogHouseBound → LogHouseNormProperties → IndeterminateLogHouseBound

end ArithmeticCore.Gadget
