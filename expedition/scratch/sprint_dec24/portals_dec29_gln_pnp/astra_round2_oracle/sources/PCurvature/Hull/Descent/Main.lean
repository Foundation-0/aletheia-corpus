import PCurvature.Hull.Descent.Slopes
import PCurvature.Hull.Descent.Words

namespace PCurvatureTheory.Hull
open GaussianVarieties

theorem Descends.hull [Ground] {F m σ γ α : Type} [Field F] [NumberField F] [Algebra F Qbar] [Fintype σ] [DecidableEq σ] [Finite m]
    (P : Params F γ α) (R : Recipe F m σ γ α) (a : ℝ) : Descends F (P.hull R a) := (((op P R.test).peak a).map .fst).image (op P R.out)

end PCurvatureTheory.Hull
