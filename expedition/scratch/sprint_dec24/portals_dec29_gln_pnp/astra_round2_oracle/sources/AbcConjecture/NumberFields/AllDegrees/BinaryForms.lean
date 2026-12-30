import AbcConjecture.NumberFields.AllDegrees.Calculus
import AbcConjecture.NumberFields.AllDegrees.Lattice

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField UniformInequality Module
open AbcFoundations.WittJets.PrimeClasses (ex)

abbrev FormLetter (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def formRelation {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (FormLetter r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def shearForm {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure FormData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : FormLetter r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (formRelation r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  slow : r * lh s₀ ≤ o ∧ lh n₀ ≤ o ∧ lh M ≤ o ∧ ∀ i, lh (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : lh (z (.inl 0)) ≤ h + o ∧ lh (z (.inl 1)) ≤ h + o ∧ h - o ≤ logNorm (z (.inl 0))
  unit : r * lh (z (.inl 2)) ≤ q * h - A + o ∧ lh (z (.inl 3)) ≤ A + o
  gain : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ logNorm (z (.inl 7))
  all : ∀ l, lh (z l) ≤ (K + q + 1) * (h + o)

def formError (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + logRootDisc F))

def FormDataExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    formError q r F H ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : FormLetter r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      FormData q r K (shearForm j G) (AbcVojtaHyperbolicity.ht ((a : F) / b)) (formRadical q G a b) A (formError q r F H) z s₀ n₀ M

def FormOf (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, CalcOneWith B → FormPolylogWith (Φ B)

theorem allDegreesWith_of_calc {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : CalcOneWith B) (h₁ : FormOf Φ)
    (h₂ : PolylogOfForm) (h₃ : ThresholdLe) : PolylogWith (fun n => Φ B 3 (n + 1)) ∧
      AllDegreesWith fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : PolylogWith fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, allDegreesWith_of h₃ h⟩

end AbcNumberFields.DegreeFree
