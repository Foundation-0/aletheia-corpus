import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality MvPolynomial
open AbcFoundations.WittJets.PrimeClasses (ex)

structure PointElementBounds (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  ua : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  uc : Fin (r ^ 2 + 1) → 𝓞 F
  na : ℤ
  nb : ℤ
  nc : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  sa : ℤ
  sb : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  ea : (na : 𝓞 F) * a = (∏ j, ua j ^ ex r j) * a₂
  eb : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  ec : (nc : 𝓞 F) * c = (∏ j, uc j ^ ex r j) * c₂
  eα : ζ * α = sa
  eβ : ξ * β = sb
  eM : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : na ≠ 0 ∧ nb ≠ 0 ∧ nc ≠ 0 ∧ sa ≠ 0 ∧ sb ≠ 0 ∧ M₀ ≠ 0

namespace PointElementBounds
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r)
def M₁ : ℤ := R.sa ^ r * R.sb ^ r * R.na * R.nb * R.nc
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.ua j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.uc j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.sb : 𝓞 F) ^ r * R.nb * R.nc * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.sa : 𝓞 F) ^ r * R.na * R.nc * R.b₂
def c₁ : 𝓞 F := (R.sa : 𝓞 F) ^ r * (R.sb : 𝓞 F) ^ r * R.na * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.uc j ^ (ex r j - 1))
end PointElementBounds

def letterMap {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r) : FieldLetter r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.ua, R.ub, R.uc] vj.1 vj.2

def SplitBounds {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * lD F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lh (∏ j, u j ^ k j) ≤ lh y + (r : ℝ) ^ 4 * lD F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - logRad (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))

def NearUnitBounds {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * lD F ∧ lh (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * lD F ∧
    lh α ≤ lh y / r + finrank ℚ F * lD F

structure RepresentativeElementBounds {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PointElementBounds F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  bc : lh R.c ≤ AbcVojtaHyperbolicity.ht X + lD F
  ba : lh R.a ≤ AbcVojtaHyperbolicity.ht X + lD F + (3 * finrank ℚ F + 1)
  bb : lh (R.c - R.a) ≤ AbcVojtaHyperbolicity.ht X + lD F + (3 * finrank ℚ F + 1) + 1
  nc : finrank ℚ F * (AbcVojtaHyperbolicity.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * lD F
  rad : logRad (Ideal.span {R.a}) + logRad (Ideal.span {R.c - R.a}) + logRad (Ideal.span {R.c}) ≤
    finrank ℚ F * AbcVojtaHyperbolicity.normalizedLogRadical X + 3 * (finrank ℚ F * lD F)
  sa : SplitBounds r R.ua R.na R.a
  sb : SplitBounds r R.ub R.nb (R.c - R.a)
  sc : SplitBounds r R.uc R.nc R.c
  nearUnitBoundsFirst : NearUnitBounds r R.ζ R.α R.sa R.a
  nub : NearUnitBounds r R.ξ R.β R.sb (R.c - R.a)
  bzM : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + bezoutConst (finrank ℚ F) * lD F
  auxiliaryProperty : lh R.s₀ ≤ finrank ℚ F * lh R.c + bezoutConst (finrank ℚ F) * lD F

def FormPointDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : PointElementBounds F r, RepresentativeElementBounds R X

def LetterRelations : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : PointElementBounds F r) (i : Fin 7),
  aeval (letterMap R) (rel r i) = 0

def LetterSizes : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : PointElementBounds F r),
  RepresentativeElementBounds R X → δ * AbcVojtaHyperbolicity.ht X - (7 * finrank ℚ F + 5) ≤ AbcVojtaHyperbolicity.ht X - AbcVojtaHyperbolicity.normalizedLogRadical X →
  (fieldStageConst (finrank ℚ F) r : ℝ) * lD F ≤ AbcVojtaHyperbolicity.ht X →
  PointIntegerData (finrank ℚ F) r δ (AbcVojtaHyperbolicity.ht X) (fieldStageConst (finrank ℚ F) r * lD F) (letterMap R)

def LetterUpper : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : PointElementBounds F r),
  RepresentativeElementBounds R X → (fieldStageConst (finrank ℚ F) r : ℝ) * lD F ≤ AbcVojtaHyperbolicity.ht X →
  (∀ x, lh (letterMap R x) ≤ 10 * finrank ℚ F * AbcVojtaHyperbolicity.ht X) ∧
  (∀ x ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.a, FieldLetter.b, FieldLetter.c} : Set (FieldLetter r)), lh (letterMap R x) ≤ AbcVojtaHyperbolicity.ht X + fieldStageConst (finrank ℚ F) r * lD F) ∧
  (lh (letterMap R FieldLetter.al) ≤ AbcVojtaHyperbolicity.ht X / r + fieldStageConst (finrank ℚ F) r * lD F ∧
    lh (letterMap R FieldLetter.be) ≤ AbcVojtaHyperbolicity.ht X / r + fieldStageConst (finrank ℚ F) r * lD F) ∧
  lh (letterMap R FieldLetter.m) ≤ fieldStageConst (finrank ℚ F) r * lD F

def LetterLower : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : PointElementBounds F r),
  RepresentativeElementBounds R X → δ * AbcVojtaHyperbolicity.ht X - (7 * finrank ℚ F + 5) ≤ AbcVojtaHyperbolicity.ht X - AbcVojtaHyperbolicity.normalizedLogRadical X →
  (fieldStageConst (finrank ℚ F) r : ℝ) * lD F ≤ AbcVojtaHyperbolicity.ht X →
  letterMap R FieldLetter.c ≠ 0 ∧ letterMap R FieldLetter.m ≠ 0 ∧
  finrank ℚ F * (AbcVojtaHyperbolicity.ht X - fieldStageConst (finrank ℚ F) r * lD F) ≤ lp (Algebra.norm ℤ (letterMap R FieldLetter.c)) ∧
  finrank ℚ F * (lh (letterMap R FieldLetter.a0) + lh (letterMap R FieldLetter.b0) + AbcVojtaHyperbolicity.ht X * (δ - 6 / r) - fieldStageConst (finrank ℚ F) r * lD F) ≤
    lp (Algebra.norm ℤ (letterMap R FieldLetter.psi)) ∧
  lp (Algebra.norm ℤ (letterMap R FieldLetter.psi)) ≤ 10 * finrank ℚ F * AbcVojtaHyperbolicity.ht X

def RepresentativeElementsOf : Prop := Representative → RadicalBound → Split → NearUnit → Bezout → FormPointDataExists
def LetterUpperOf : Prop := HouseCalculus → LetterUpper
def LetterLowerOf : Prop := HouseCalculus → LetterLower

end AbcNumberFields.F
