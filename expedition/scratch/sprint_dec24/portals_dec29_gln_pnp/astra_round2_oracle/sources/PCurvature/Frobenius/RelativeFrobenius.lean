import PCurvature.Frobenius.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

noncomputable section
namespace PCurvatureTheory.Crystal
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {T T' : Sys ℤ_[p] ι}

def rel (Φ : Crystal T) (n : ℕ) (α : ℂ_[p]) : Matrix (ι × ι) (ι × ι) ℂ_[p] := (Φ.frob n α).transpose ⊗ₖ (Φ.frob n 0)⁻¹

def Conj (Φ : Crystal T) (Φ' : Crystal T') (τ : ℂ_[p] ≃+* ℂ_[p]) : Prop :=
  ∀ n > 0, ∀ α ∈ T.points n, ∀ z, IsAlgebraic ℤ z → (Φ'.rel n α).charpoly.rootMultiplicity (τ z) = (Φ.rel n α).charpoly.rootMultiplicity z

end PCurvatureTheory.Crystal
