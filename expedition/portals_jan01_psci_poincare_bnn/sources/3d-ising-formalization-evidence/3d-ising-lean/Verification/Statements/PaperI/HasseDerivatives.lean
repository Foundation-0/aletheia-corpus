import Verification.Statements.Prelude

noncomputable section

namespace Ising3D

/-! ## Hasse derivatives and Laurent series

Theorem 4.5 works modulo two. A Hasse derivative uses the integer binomial
coefficient directly, so its definition never divides by a factorial.
-/

section
noncomputable section
open scoped Polynomial PowerSeries
section HasseDeriv
variable {R : Type*} [CommSemiring R]

/-- The `j`-th Hasse derivative `∂^{[j]} f = Σ_n binom(n + j, j) f_{n+j} zⁿ` of a power series
`f = Σ_n f_n zⁿ`. -/
def hasseObsDeriv (j : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Nat.choose (n + j) j : R) * PowerSeries.coeff (n + j) f

end HasseDeriv
section Jets

/-- The field `(ZMod p)⸨z⸩` of Laurent series as an algebra over the field `RatFunc (ZMod p)`
of rational functions: Mathlib's scoped instance `RatFunc.liftAlgebra`, specialised and made
available without `open scoped RatFunc` (with the general scoped instance in scope, instance
search for the module structure of intermediate fields exceeds the default limits). -/
instance hasseObsLaurentAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) :=
  RatFunc.liftAlgebra (ZMod p) (LaurentSeries (ZMod p))

end Jets
end

end

end Ising3D
