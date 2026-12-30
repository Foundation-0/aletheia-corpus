import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.F
open AbcFoundations.WittJets.PrimeClasses (ex)

def ShearedScaledPointExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, lh (G.coeff i) ≤ B) → b ≠ 0 → formEval G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      formEval (shear (j : 𝓞 F) G) num den ≠ 0 ∧ formEval (shear (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, lh ((shear (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, AbcVojtaHyperbolicity.ht ((a : F) / b) - finrank ℚ F * lD F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      lh num ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + lD F + Real.log (finrank ℚ F + q + 1) ∧
      lh den ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + lD F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * lD F

def DiscData : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → formEval G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, lh (G.coeff i) ≤ B') →
    ∃ (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ₀ ≠ 0 ∧
      u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀ ∧
      lh Δ₀ ≤ 8 * q ^ 2 * (B' + 1)

def FormPointDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, lh (G.coeff i) ≤ B) → b ≠ 0 → formEval G a b ≠ 0 → ∃ R : ShearedPointData F r, R.Good q G a b B

def LetterRelations : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedPointData F r), R.Good q G a b B →
    ∀ i, eval (R.letters G K') (relation (𝓞 F) r K' (R.form G) R.nearConst R.splitConst R.bezoutValue i) = 0

def SizesBasic : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedPointData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
    (∀ i, lh ((R.form G).coeff i) ≤ fieldConst (finrank ℚ F) q r * (lD F + B)) ∧
    r * lp R.nearConst ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lp R.splitConst ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lp R.bezoutValue ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lh (R.discriminant G) ≤ fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    R.num ≠ 0 ∧ R.discriminant G ≠ 0 ∧
    lh R.num ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lh R.den ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    finrank ℚ F * (AbcVojtaHyperbolicity.ht ((a : F) / b) - fieldConst (finrank ℚ F) q r * (lD F + B)) ≤
      lp (Algebra.norm ℤ R.num)

def SizesNearUnit : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedPointData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
    0 ≤ logNorm (R.value G) / finrank ℚ F ∧
    logNorm (R.value G) / finrank ℚ F ≤
      q * AbcVojtaHyperbolicity.ht ((a : F) / b) + fieldConst (finrank ℚ F) q r * (lD F + B) ∧
    lh R.beta ≤ (q * AbcVojtaHyperbolicity.ht ((a : F) / b) - logNorm (R.value G) / finrank ℚ F +
      fieldConst (finrank ℚ F) q r * (lD F + B)) / r ∧
    lh (R.value G * R.zeta ^ r) ≤
      logNorm (R.value G) / finrank ℚ F + fieldConst (finrank ℚ F) q r * (lD F + B)

def SizesLead : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedPointData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
    finrank ℚ F * (K' * (AbcVojtaHyperbolicity.ht ((a : F) / b) - fieldConst (finrank ℚ F) q r * (lD F + B)) +
      (1 - 2 / (r : ℝ)) * (logNorm (R.value G) / finrank ℚ F) - truncatedRadical q G a b -
      fieldConst (finrank ℚ F) q r * (lD F + B)) ≤ lp (Algebra.norm ℤ (R.num ^ K' * R.gain))

def SizesAll : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShearedPointData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Good q G a b B →
  (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
    ∀ x, lh (R.letters G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * AbcVojtaHyperbolicity.ht ((a : F) / b)

def ShearedScaledPointOf : Prop :=
  PointRepresentative → PlaceLower → ShearChoice → ShearAlgebra → ShearCoeff → HouseCalculus → ShearedScaledPointExists
def DiscDataOf : Prop := AffineCoeff → AffineSeparable → ResultantData → DiscData
def FormPointDataExistsOf : Prop := ShearedScaledPointExists → DiscData → ShearAlgebra → ShearSquarefree → TruncatedScale → TruncatedShear →
  NearUnitSharp → RadicalTruncated → Split → Bezout → FormPointDataExists
def SizesNearUnitOf : Prop := FormValueSize → HouseCalculus → SizesNearUnit
def SizesLeadOf : Prop := HouseCalculus → SizesLead
def SizesAllOf : Prop := FormValueSize → HouseCalculus → SizesAll

end AbcNumberFields.BinaryForm
