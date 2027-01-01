import Verification.Statements.PaperI.ThermodynamicJets

noncomputable section

namespace Ising3D

/-! ## The growth condition

In Theorem 4.5 fix an integral representative `E` of `exp p`. For any proposed
constant `C` there is a weight cutoff `N` where the dimension exceeds
`C (N + 1)²`. This is a statement about the absence of a uniform bound.
-/

section
noncomputable section
open PowerSeries

/-- The statement of Theorem 4.5 (`artIndep_superquadratic`) as a proposition: for every
`E ∈ 1 + tℤ⟦t⟧` with `exp p = E`, `dim 𝒲_{Ḡ}(N) / N²` is unbounded, where `G(z) = E(z²)`. -/
def artIndep_growthStatement : Prop :=
  ∀ E : ℤ⟦X⟧, constantCoeff E = 1 →
    (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E →
      ∀ C : ℕ, ∃ N : ℕ, C * (N + 1) ^ 2 < Module.finrank (ZMod 2)
        (artIndepWeightSpan (map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E)) N)

end

end

end Ising3D
