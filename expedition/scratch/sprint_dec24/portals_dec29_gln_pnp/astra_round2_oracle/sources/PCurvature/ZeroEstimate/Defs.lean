import PCurvature.Defs
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace PCurvatureTheory.Zero
open Polynomial
open scoped PowerSeries
variable {R ι τ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype τ] (S : Sys R ι) (B : τ → Matrix ι ι R[X])

def family : Sys (MvPolynomial τ R) ι :=
  { S.map MvPolynomial.C with
    A := S.A.map (Polynomial.map MvPolynomial.C) + ∑ t, (MvPolynomial.X t : MvPolynomial τ R) • (B t).map (Polynomial.map MvPolynomial.C) }

def Effective : Prop :=
  ∀ (c : τ → R) (f : Matrix ι ι R[X]) (g : R[X]), g ≠ 0 →
    g ^ 2 • ∑ t, c t • B t = S.q • (g • f.map derivative - derivative g • f) + g • (f * S.A - S.A * f) → c = 0

abbrev Mon (τ : Type*) (k : ℕ) := {α : τ →₀ ℕ // α.degree < k}

instance (k : ℕ) : Fintype (Mon τ k) := (Finsupp.finite_of_degree_lt k).fintype

def value {R' : Type*} [CommRing R'] [Algebra R R'] {n W : ℕ} (ℓ : (Fin n → Fin W) → R) (y : Fin n → R'⟦X⟧) : R' :=
  ∑ β, ℓ β • ∏ i, PowerSeries.coeff (β i) (y i)

def values [Algebra ℚ R] {n W : ℕ} (Φ : Set ((Fin n → Fin W) → R)) (N : ℕ) : Set (MvPolynomial τ R) :=
  {v | ∃ ℓ ∈ Φ, ∃ (j : Fin n → ℕ) (a b : Fin n → ι), (∀ i, j i ≤ N) ∧
    v = value ℓ fun i => PowerSeries.X ^ j i * (family S B).fund (a i) (b i)}

end PCurvatureTheory.Zero
