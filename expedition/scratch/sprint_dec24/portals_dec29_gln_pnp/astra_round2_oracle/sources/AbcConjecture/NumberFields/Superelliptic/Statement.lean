module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Superelliptic
open NumberField IsDedekindDomain Module Polynomial AbcVojtaHyperbolicity

section
variable {F : Type} [Field F] [NumberField F]

def coeffSum (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def logRootDiscr : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def Good {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def badCount {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ Good b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def MeetsWithOrder {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, Good b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def Hyperbolic (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def FreeAt (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logRootDiscr F + 200 * m ^ 2 * (coeffSum f + 1) + C

def Free : Prop := ∀ m d, ∃ C, FreeAt m d C
def FreeEff : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, FreeAt m d (C m d)

def SharpUpTo (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, AtSharp d ε C

def FivePoints : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → MeetsWithOrder b 2 α x → SharpUpTo (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (badCount b + logRootDiscr F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def FourPoints : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → MeetsWithOrder b 3 α x → SharpUpTo (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (badCount b + logRootDiscr F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def ThreePoints : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → MeetsWithOrder b n α x →
    SharpUpTo (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (badCount b + logRootDiscr F + 1) + C + 3 * ∑ i, ht (α i) + 10

def DegreeFreeHeightBoundExplicit : Prop := ∀ (m d : ℕ) (C : ℝ), SharpUpTo (54 * m.factorial * d) (1 / 67) C → FreeAt m d (17 * C)

def HeightLaws : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def LocalDifferent : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def DiscriminantBound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    logRootDiscr L ≤ logRootDiscr F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def KummerStep : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, Good b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    badCount (algebraMap F L ∘ b) + logRootDiscr L ≤ badCount b + logRootDiscr F + Real.log n
def KummerStepOf : Prop := LocalDifferent → DiscriminantBound → KummerStep

def KummerTower : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, Good b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      badCount (algebraMap F L ∘ b) + logRootDiscr L ≤ badCount b + logRootDiscr F + k * Real.log n
def KummerTowerOf : Prop := KummerStep → KummerTower

def MeetsExtend : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), MeetsWithOrder b n α x →
    MeetsWithOrder (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def Deep {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def DeepCount : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, Good b v → Deep (v.valuation F) k u) →
    normalizedLogRadical u ≤ badCount b + (3 * ht u + Real.log 2) / k

def SquaresDeep : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    Deep v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def CubesDeep : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    Deep v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def FivePointsOf : Prop := HeightLaws → KummerTower → MeetsExtend → DeepCount → SquaresDeep → FivePoints
def FourPointsOf : Prop := HeightLaws → KummerTower → MeetsExtend → DeepCount → CubesDeep → FourPoints
def ThreePointsOf : Prop := HeightLaws → DeepCount → ThreePoints

def RootStep : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    logRootDiscr L ≤ logRootDiscr F + f.natDegree * (coeffSum f + 2)
def RootStepOf : Prop := HeightLaws → LocalDifferent → DiscriminantBound → RootStep

def Splitting : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ coeffSum f + 1) ∧ logRootDiscr L ≤ logRootDiscr F + f.natDegree ^ 2 * (coeffSum f + 2)
def SplittingOf : Prop := HeightLaws → RootStep → Splitting

def BadCountBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ badCount b ∧ badCount b ≤ 2 * ∑ i, ht (b i)

def DegreeFreeHeightBoundExplicitOf : Prop := HeightLaws → Splitting → BadCountBound → FivePoints → FourPoints → ThreePoints → DegreeFreeHeightBoundExplicit
def FreeOf : Prop := DegreeFreeHeightBoundExplicit → (UniformSharp → Free) ∧ (UniformSharpEff → FreeEff)

end AbcNumberFields.Superelliptic
