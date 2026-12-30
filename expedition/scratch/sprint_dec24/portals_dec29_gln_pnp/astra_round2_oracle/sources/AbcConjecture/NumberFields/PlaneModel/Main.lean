import AbcConjecture.NumberFields.Foundations.Statement

noncomputable section
namespace AbcNumberFields.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev Qb := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra Qb Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : Qb, a ≠ 0 → v (algebraMap Qb Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank Qb (Submodule.span Qb {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def High (G : MvPolynomial (Fin 2) Qb) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qb Ω) (x y : Ω) (g : ℕ),
    Transcendental Qb x ∧ Qb⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

def Written : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Qb) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → High (map i G) → (∀ m, AbcVojtaHyperbolicity.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, AbcVojtaHyperbolicity.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end AbcNumberFields.PlaneModel
