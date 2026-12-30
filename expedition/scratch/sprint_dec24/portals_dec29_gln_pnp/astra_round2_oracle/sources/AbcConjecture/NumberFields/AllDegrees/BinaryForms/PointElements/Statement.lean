import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcFoundations.WittJets.PrimeClasses (ex)

def coverLog (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * coverRadius F)

def errorUnit (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDisc F

def pointValue {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : FormLetter r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (shearForm j G)

def CoverFacts : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDisc F ∧ 2 ≤ coverRadius F ∧
  coverLog F ≤ 2 * errorUnit F ∧ 1 ≤ errorUnit F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def LogNormLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm x ∧ logNorm x ≤ lh x ∧ logNorm (x * y) = logNorm x + logNorm y ∧
  (∀ k : ℕ, logNorm (x ^ k) = k * logNorm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x

def ShiftLeError : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ formError q r F H

def BalancedPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * coverLog F

def NearUnitBalanced : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ lh s₀ ≤ 2 * coverLog F ∧
    r * lh β ≤ lh y - logNorm y + r * coverLog F ∧ lh (y * ζ ^ r) ≤ logNorm y + 2 * r * coverLog F

def PartsBalanced : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y = (∏ j, u j ^ ex r j) * y' ∧
    lh n₀ ≤ (r ^ 4 + 1) * coverLog F ∧ lh y' ≤ lh y + (r ^ 4 + 1) * coverLog F ∧
    (∀ j, lh (u j) ≤ logNorm y + coverLog F) ∧ lh (∏ j, u j ^ (ex r j - 1)) ≤ logNorm y + r ^ 4 * coverLog F ∧
    (1 - 2 / (r : ℝ)) * logNorm y - AbcNumberFields.F.logRad (Ideal.span {y}) / finrank ℚ F ≤
      logNorm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def NearUnitSplit : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β = s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    lh ζ' ≤ lh φ + coverLog F ∧ lh ρ' ≤ lh β + lh s₀ + coverLog F

def SmallBezout : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * coverLog F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ lh M ≤ 2 * coverLog F ∧ lh t' ≤ lh x + coverLog F ∧
    lh s' ≤ lh y + 3 * coverLog F

def PointStep : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (shearForm j G) ≠ 0 ∧ eval ![x, y] (shearForm j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    lh x ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + coverLog F + Real.log (finrank ℚ F + q + 1) ∧
    lh y ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) + coverLog F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * coverLog F ∧
    lh (eval ![x, y] (shearForm j G)) ≤ H + Real.log (q + 1) + q * (AbcVojtaHyperbolicity.ht ((a : F) / b) + coverLog F) ∧
    AbcNumberFields.F.logRad (Ideal.span {eval ![x, y] (shearForm j G)}) / finrank ℚ F ≤ formRadical q G a b + coverLog F ∧
    ∀ i, lh ((shearForm j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure PointElementBounds {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H h N : ℝ)
    (j : ℕ) (z : FormLetter r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (formRelation r K (shearForm j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (shearForm j G) ≠ 0
  value_ne : pointValue j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, lh ((shearForm j G).coeff i) ≤ H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : lh s₀ ≤ 2 * coverLog F ∧ lh n₀ ≤ (r ^ 4 + 1) * coverLog F ∧ lh M ≤ 2 * coverLog F
  value : lh (pointValue j G z) ≤ H + Real.log (q + 1) + q * (h + coverLog F)
  point : lh (z (.inl 0)) ≤ h + coverLog F + Real.log (finrank ℚ F + q + 1) ∧ lh (z (.inl 1)) ≤ h + coverLog F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm (z (.inl 0))
  unit : r * lh (z (.inl 2)) ≤ lh (pointValue j G z) - logNorm (pointValue j G z) + r * coverLog F ∧
    lh (z (.inl 3)) ≤ logNorm (pointValue j G z) + 2 * r * coverLog F
  gain : K * logNorm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm (pointValue j G z) - N - coverLog F) ≤
    logNorm (z (.inl 7))
  lead_size : lh (z (.inl 7)) ≤ K * lh (z (.inl 0)) + logNorm (pointValue j G z) + r ^ 4 * coverLog F
  sizes : lh (z (.inl 4)) ≤ lh (z (.inl 7)) + coverLog F ∧ lh (z (.inl 5)) ≤ lh (z (.inl 2)) + 3 * coverLog F ∧
    lh (z (.inl 6)) ≤ lh (pointValue j G z) + (r ^ 4 + 1) * coverLog F ∧
    lh (z (.inl 8)) ≤ lh (z (.inl 1)) + 3 * coverLog F ∧ lh (z (.inl 9)) ≤ lh (z (.inl 0)) + coverLog F ∧
    ∀ i, lh (z (.inr i)) ≤ logNorm (pointValue j G z) + coverLog F

def ExistsPointElementBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : FormLetter r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    PointElementBounds q r K G H (AbcVojtaHyperbolicity.ht ((a : F) / b)) (formRadical q G a b) j z s₀ n₀ M

def FormDataOfPointElements : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : FormLetter r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H → formError q r F H ≤ h →
  PointElementBounds q r K G H h N j z s₀ n₀ M →
  FormData q r K (shearForm j G) h N (logNorm (pointValue j G z)) (formError q r F H) z s₀ n₀ M

end AbcNumberFields.DegreeFree.Form.Data
