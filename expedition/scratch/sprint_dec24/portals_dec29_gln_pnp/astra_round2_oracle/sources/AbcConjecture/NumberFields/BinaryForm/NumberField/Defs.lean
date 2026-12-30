import AbcConjecture.NumberFields.BinaryForm.Statement
import AbcConjecture.NumberFields.FieldSide.Statements

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.F
open AbcFoundations.WittJets.PrimeClasses (ex)

def shear {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def fieldConst (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + bezoutConst d

structure ShearedPointData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  nearConst : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  splitConst : ℤ
  rest : 𝓞 F
  bezoutA : 𝓞 F
  bezoutB : 𝓞 F
  bezoutValue : ℤ
  discConst : 𝓞 F
  discU : Polynomial (𝓞 F)
  discW : Polynomial (𝓞 F)

namespace ShearedPointData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def form (R : ShearedPointData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := shear (R.shift : 𝓞 F) G

def value (R : ShearedPointData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := formEval (R.form G) R.num R.den

def gain (R : ShearedPointData F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure Good (R : ShearedPointData F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  same_point : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  near : R.zeta * R.beta = R.nearConst
  split : (R.splitConst : 𝓞 F) * R.value G = (∏ j, R.part j ^ ex r j) * R.rest
  bezout : R.bezoutA * R.num + R.bezoutB * R.den = R.bezoutValue
  disc : R.discU * affinePart (R.form G) + R.discW * Polynomial.derivative (affinePart (R.form G)) =
    Polynomial.C R.discConst
  den_ne : R.den ≠ 0
  value_ne : R.value G ≠ 0
  const_ne : R.nearConst ≠ 0 ∧ R.splitConst ≠ 0 ∧ R.bezoutValue ≠ 0 ∧ R.discConst ≠ 0
  lead_ne : formEval (R.form G) 0 1 ≠ 0
  homog : (R.form G).IsHomogeneous q
  coeff : ∀ i, lh ((R.form G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  disc_size : lh R.discConst ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  place_lower : ∀ w : InfinitePlace F, AbcVojtaHyperbolicity.ht ((a : F) / b) - Module.finrank ℚ F * lD F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  num_size : lh R.num ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + lD F + Real.log (Module.finrank ℚ F + q + 1)
  den_size : lh R.den ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + lD F
  gcd_size : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * lD F
  near_const : Real.log |(R.nearConst : ℝ)| ≤ Module.finrank ℚ F * lD F
  core_size : lh (R.value G * R.zeta ^ r) ≤ logNorm (R.value G) / Module.finrank ℚ F + r * lD F
  beta_size : lh R.beta ≤ (lh (R.value G) - logNorm (R.value G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * lD F
  split_const : Real.log |(R.splitConst : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * lD F
  part_size : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    lh (∏ j, R.part j ^ k j) ≤ lh (R.value G) + (r : ℝ) ^ 4 * lD F
  gain_norm : (1 - 2 / (r : ℝ)) * logNorm (R.value G) - logRad (Ideal.span {R.value G}) ≤ logNorm R.gain
  radical : logRad (Ideal.span {R.value G}) ≤
    Module.finrank ℚ F * truncatedRadical q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  bezout_value : Real.log |(R.bezoutValue : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + bezoutConst (Module.finrank ℚ F) * lD F
  bezout_size : lh R.bezoutA ≤ Module.finrank ℚ F * lh R.den + bezoutConst (Module.finrank ℚ F) * lD F

def letters (R : ShearedPointData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : Letter r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.value G * R.zeta ^ r, R.zeta, R.rest, R.num ^ K' * R.gain, R.bezoutA,
    R.bezoutB] R.part

def discriminant (R : ShearedPointData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := formEval (R.form G) 0 1 * R.discConst

end ShearedPointData

end AbcNumberFields.BinaryForm
