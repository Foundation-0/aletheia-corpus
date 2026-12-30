import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FilteredMeans
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.EigenformChoices

namespace FormsAsCovers.Summit.Main
open FormsAsCovers.Statement
open FormsOfAllRanks.Statement (Eigenform)
open AutomorphicGLn.Statement (Forms)

variable {k : Type} [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] {n : ℕ}

theorem geometry (f : Eigenform n k) (rank : 3 ≤ n) (allowed : Allowed f) : Close.Geometry f := geometry_of f (·.not_persists) rank allowed

theorem allowed_isCover {F : Forms k} (known : F.SatisfiesClassicalTheorems) (pos : 1 ≤ n) (f : Eigenform n k) (allowed : Allowed f) : IsCover f :=
  have := Close.isImaginaryQuadratic (k := k); Close.isCover_quadratic known (geometry f · allowed) pos

theorem every_form (known : Tempered.KnownAtInfinity) : Gaussian ∧ Rational :=
  Close.cusp_forms_are_covers_of_geometry fun _ _ _ _ _ f rank => geometry f rank (allowed_of_known f known (Nat.le_of_succ_le rank))

end FormsAsCovers.Summit.Main
