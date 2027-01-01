import Verification.Statements.Prelude

noncomputable section

namespace Ising3D

/-! ## Laurent series over the complex numbers -/

section
open scoped PowerSeries Polynomial LaurentSeries
noncomputable section

/-- The field `ℂ⸨z⸩` of Laurent series as an algebra over `ℂ(z)` (Mathlib's scoped
`RatFunc.liftAlgebra`, specialised as in `hasseObsLaurentAlgebra`). -/
instance comb_laurentAlgebraC : Algebra (RatFunc ℂ) (LaurentSeries ℂ) :=
  RatFunc.liftAlgebra ℂ (LaurentSeries ℂ)

end

end

end Ising3D
