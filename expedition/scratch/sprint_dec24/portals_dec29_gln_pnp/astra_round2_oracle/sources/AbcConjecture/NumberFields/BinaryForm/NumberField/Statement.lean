import AbcConjecture.NumberFields.BinaryForm.NumberField.Defs

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.F

def PairHeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcVojtaHyperbolicity.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def PointRepresentative : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + lD F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * lD F

def PlaceLower : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ AbcVojtaHyperbolicity.ht ((x : F) / y) + lD F) →
  ∀ w : InfinitePlace F, AbcVojtaHyperbolicity.ht ((x : F) / y) - finrank ℚ F * lD F ≤ Real.log (max (w (x : F)) (w (y : F)))

def ShearChoice : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ formEval G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def ShearAlgebra : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (shear j G).IsHomogeneous q) ∧
  (∀ x y : R, formEval (shear j G) (x + j * y) y = formEval G x y) ∧
  formEval (shear j G) 0 1 = formEval G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (shear j G) = shear (f j) (map f G)) ∧
  shear (-j) (shear j G) = G

def ShearSquarefree : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (shear j G)

def ShearCoeff : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, lh (G.coeff i) ≤ B) →
    ∀ i, lh ((shear (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def AffineCoeff : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (affinePart G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), affinePart (map f G) = (affinePart G).map f

def AffineSeparable : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → formEval G 0 1 ≠ 0 →
    (affinePart G).natDegree = q ∧ (affinePart G).Separable

def ResultantData : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, lh (f.coeff i) ≤ B') →
    ∃ (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ₀ ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C Δ₀ ∧
      lh Δ₀ ≤ 8 * q ^ 2 * (B' + 1)

def NearUnitSharp : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * lD F ∧
    lh (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * lD F ∧
    lh α ≤ (lh y - logNorm y / finrank ℚ F) / r + finrank ℚ F * lD F

def RadicalTruncated : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → formEval G x y ≠ 0 →
    logRad (Ideal.span {formEval G x y}) ≤
      finrank ℚ F * truncatedRadical q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def TruncatedScale : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    truncatedRadical q G a₁ μ = truncatedRadical q G a b

def TruncatedShear : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), truncatedRadical q (shear (j : 𝓞 F) G) (x + j * y) y = truncatedRadical q G x y

def FormValueSize : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, lh (G.coeff i) ≤ B) →
    lh (formEval G x y) ≤ B + Real.log (q + 1) + q * max (lh x) (lh y)

def PairHeightOf : Prop := HeightFraction → PairHeight
def PointRepresentativeOf : Prop := MinkowskiUpper → PairHeight → PointRepresentative
def PlaceLowerOf : Prop := PairHeight → PlaceLower
def ShearSquarefreeOf : Prop := ShearAlgebra → ShearSquarefree
def NearUnitSharpOf : Prop := MinkowskiUpper → HouseCalculus → NearUnitSharp
def TruncatedShearOf : Prop := ShearAlgebra → TruncatedShear

end AbcNumberFields.BinaryForm
