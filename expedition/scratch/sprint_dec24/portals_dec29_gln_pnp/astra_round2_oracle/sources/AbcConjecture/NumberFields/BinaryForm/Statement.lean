module
public import AbcConjecture.NumberFields.BinaryForm.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality

def AlgStage : Prop :=
  ∀ q s l m κ d r k : ℕ, RootCertificate q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → sizeBound d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : LocalData p (JetTheory.Kb p) d q, ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, bar p _ (JetTheory.Kb p) (∏ i, X (Letter.numer, i) ^ e i) ∈
        stageSpace p (JetTheory.Kb p) d r m k (L.relations r (leadPow q m)) τ (stageSize d q r s l m κ τ)
          (stageExp d q s l m κ) (d + 1)


def affinePart {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def RootsAt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (JetTheory.Kb p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (formEval G 0 1) →
    ∀ (Δ₀ : WittVector p (JetTheory.Kb p)) (u w : Polynomial (WittVector p (JetTheory.Kb p))), IsUnit Δ₀ →
      u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀ →
      ∃ θ : Fin q → WittVector p (JetTheory.Kb p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (formEval G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure FormData (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : Letter r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (relation (𝓞 F) r K' G s₀ n₀ M i) = 0
  homog : G.IsHomogeneous q
  coeff : ∀ i, lh (G.coeff i) ≤ o
  disc : ∃ (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = formEval G 0 1 * Δ₀ ∧
    u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z Letter.numer ≠ 0
  const : r * lp s₀ ≤ o ∧ lp n₀ ≤ o ∧ lp M ≤ o ∧ lh Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : lh (z Letter.numer) ≤ h + o ∧ lh (z Letter.denom) ≤ h + o
  norm_a : d * (h - o) ≤ lp (Algebra.norm ℤ (z Letter.numer))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : lh (z Letter.beta) ≤ (q * h - A + o) / r
  core : lh (z Letter.core) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ lp (Algebra.norm ℤ (z Letter.lead))
  all : ∀ x, lh (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def FieldStage (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, lh (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → formEval G a b ≠ 0 →
      cF d q r * (lD F + B) ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : Letter r → 𝓞 F),
        AbcVojtaHyperbolicity.ht ((a : F) / b) ≤ h ∧
        FormData d q r K' G' s₀ n₀ M Δ h (cF d q r * (lD F + B)) A (truncatedRadical q G a b) z

end AbcNumberFields.BinaryForm
