import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace PCurvatureTheory
open scoped Matrix.Norms.Operator
universe u

theorem exists_normed (R : Type u) [CommRing R] [Algebra ℂ R] [FiniteDimensional ℂ R] :
    ∃ (R' : Type u) (_ : NormedCommRing R') (_ : NormedAlgebra ℂ R'), FiniteDimensional ℂ R' ∧ CompleteSpace R' ∧ Nonempty (R ≃ₐ[ℂ] R') := by
  let b := Module.finBasis ℂ R
  let n : NormedCommRing R := NormedCommRing.induced R _ (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective b)
  let m : NormedAlgebra ℂ R := NormedAlgebra.induced ℂ R _ (Algebra.leftMulMatrix b)
  exact ⟨R, n, m, ‹_›, FiniteDimensional.complete ℂ R, ⟨.refl⟩⟩

end PCurvatureTheory
