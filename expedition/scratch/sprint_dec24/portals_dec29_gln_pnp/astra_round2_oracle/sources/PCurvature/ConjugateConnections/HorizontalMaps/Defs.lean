import PCurvature.ConjugateConnections.Basic

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries

variable {μ : Type} [Fintype μ] [DecidableEq μ]

def Isomonodromic (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) (q' : ℂ[X]) (A' : Matrix μ μ ℂ[X]) : Prop :=
  ∃ R : ℂ → Matrix μ μ ℂ, (∃ z, (q * q').eval z ≠ 0 ∧ IsUnit (R z)) ∧ ∀ z, (q * q').eval z ≠ 0 → ∀ i j,
    HasDerivAt (R · i j) ((A'.map (eval z) * R z) i j / q'.eval z - (R z * A.map (eval z)) i j / q.eval z) z

end PCurvatureTheory.Conjugate
