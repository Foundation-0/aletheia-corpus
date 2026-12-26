/- Reading edition
Proves computability of height constants, the power-free interval and box
thresholds for polynomial values and the sharp Szpiro field constant.
-/

import P.Arithmetic.N.NaturalInequalityLimit
import P.Arithmetic.I.ImportedConstantSpecifications
import P.Arithmetic.S.SharpConstantProperty
import P.Arithmetic.E.ExplicitAbelianBoundInstances

namespace ArithmeticCore.Effective.PrimrecClosure

open ArithmeticResults PolynomialValueApplications DerivedPolynomialBounds

def fieldConstantTuple (_ : Unit) :=
  (hallConstant, szpiroConstant, sizeConstant2,
    coefficientBound, faltingsConstant, periodConstant,
    divisorCountConstant, jHeightConstant, szpiroFieldSharpConst2,
    faltingsFieldConstant, faltingsFieldDiscrConstant, goodReductionConstant)

def abelianConstantTuple (_ : Unit) :=
  (ReciprocalBoundConsequences.fiftiethBound, ReciprocalBoundConsequences.specializedUnitBound, ReciprocalBoundConsequences.iteratedUnitBound,
    ReciprocalBoundConsequences.powerExponentBound, ReciprocalBoundConsequences.unitBound, ReciprocalBoundConsequences.derivedQuarterBound,
    ReciprocalBoundConsequences.thueMahlerConst, ReciprocalBoundConsequences.companionSequenceBound, ReciprocalBoundConsequences.primarySequenceBound,
    ReciprocalBoundConsequences.quarterBound, heightBoundConst, factorialProductBound)

def mixedConstantTuple (_ : Unit) :=
  (fermatExponentConst, geometricSumBoundConst, largePrimeThreshold,
    lehmerConst, integralMultipleConstant, pointCountConstant,
    heightDenominator, scaledPairBound, boundedHeightCount,
    HomogeneousMap.orbitPrimeThreshold, HomogeneousMap.twelveTermAbsSum, HomogeneousMap.polynomialRigidityBound)

def sieveAndPowerfulConstantTuple (_ : Unit) :=
  (PolynomialSieveBounds.powerFreeBoxThreshold, PolynomialSieveBounds.powerFreeExistenceThreshold, PolynomialSieveBounds.powerFreeIntervalThreshold,
    PolynomialSieveBounds.squarefreeIntervalThreshold, powerfulProgressionConst, powerfulGapExponentParam,
    powerfulGapThreshold, powerfulValueBound, primitiveDivisorConstant,
    progressionPowerBound, squarefreeValueThreshold, approxConst)

def auxiliaryConstantTuple (_ : Unit) :=
  (sIntegralMultipleConstant, sparseDigitRadicalExponent, sparseDigitPrimeDivisorConst,
    sparseDigitPowerExponentConst, sparseDigitRadicalConst, squarefreeDensityDenominator,
    binaryFormExponent, binaryFormExponent2, torsionCardConstant,
    torsionOrderConstant, UniformDegreeBound2.ExplicitInequalities2.sexticDegreeBound, EffectiveArithmeticCorollaries.factorialIndexBound)

def extraConstant (_ : Unit) :=
  (EffectiveArithmeticCorollaries.largePrimeThreshold2)

theorem computable_powBound :
    Computable fun p : ℕ × ℕ × ℕ => polynomialValueBound p.1 p.2.1 p.2.2 :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Primrec.nat_add.comp (Primrec.fst.comp .snd) (.const 2)).to_comp
    (PolynomialValues2.ExplicitInequalities2.computable_tower_parameters.2.1.comp .fst (Computable.snd.comp .snd))

theorem computable_heightConstant :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => derivedConstant p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_composedConstUniform ImportedConstants.abc_variant_constant_primrec.to_comp

theorem computable_auxConstant :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => sharpLevelConstant p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_composedConstSharp ImportedConstants.sharp_constant_primrec.to_comp

theorem computable_height_component : Computable (HomogeneousMap.orbitPrimeThreshold derivedConstant) :=
  (HomogeneousMap.computable_derived_constants computable_heightConstant).2.1

theorem computable_aux_component : Computable (HomogeneousMap.polynomialRigidityBound sharpLevelConstant) :=
  (HomogeneousMap.computable_derived_constants computable_auxConstant).1

theorem computable_powerFreeIntervalThreshold :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
      PolynomialSieveBounds.powerFreeIntervalThreshold polynomialValueBound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (PolynomialSieveBounds.univariate_thresholds_computable _ computable_powBound).1

theorem computable_powerFreeBoxThreshold :
    Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      PolynomialSieveBounds.powerFreeBoxThreshold sharpLevelConstant x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  PolynomialSieveBounds.multivariate_threshold_computable _ computable_auxConstant

theorem computable_imported_bound : Computable (sizeConstant2 ImportedConstants.importedIntegerConstant) :=
  (computable_derived_constants2 _ ImportedConstants.natural_constant_primrec.to_comp).2.2.1

theorem importedConstantComputable : Computable₂ (szpiroFieldSharpConst2 ImportedConstants.importedSharpConstant) :=
  (computable_szpiro_transforms _ ImportedConstants.sharp_constant_primrec.to_comp).2.1

end ArithmeticCore.Effective.PrimrecClosure
