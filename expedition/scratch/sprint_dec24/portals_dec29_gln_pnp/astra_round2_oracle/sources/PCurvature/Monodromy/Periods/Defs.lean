import PCurvature.DifferentialEquations.Defs
import PCurvature.ZeroEstimate.Defs
import PCurvature.Basic.Operations

noncomputable section
namespace PCurvatureTheory.Monodromy
open Matrix Polynomial
variable {R r : Type} [CommRing R] [Fintype r] [DecidableEq r] {P : Finset ℂ}

def raise (S : Sys R r) (m : ℕ) : Sys R r := S.scale (S.q ^ m) (by simpa [coeff_zero_eq_eval_zero] using S.unit.pow m)

def IsTangent (M v : Cochain P (Matrix r r ℂ)) : Prop :=
  ∀ ⦃i j k : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → z ∈ k.set → v i j * M j k + M i j * v j k = v i k

def HasPeriods (S : Sys ℂ r) (M : Cochain P (Matrix r r ℂ)) (Y : Chart P → ℂ → Matrix r r ℂ) (B : Matrix r r ℂ[X]) (v : Cochain P (Matrix r r ℂ)) :
    Prop := ∃ Z : Chart P → ℂ → Matrix r r ℂ,
  (∀ i : Chart P, ∀ z ∈ i.set, ∀ a b, HasDerivAt (Z i · a b) ((S.q.eval z)⁻¹ * (S.A.map (eval z) * Z i z + B.map (eval z) * Y i z) a b) z) ∧
    ∀ ⦃i j : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → Z i z = Z j z * (M i j)ᵀ + Y j z * (v i j)ᵀ

end PCurvatureTheory.Monodromy
