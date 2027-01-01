import Verification.Statements.PaperI.RationalPressure

noncomputable section

namespace Ising3D

/-! ## The partition function per site

Return to the single variable `z`. The full partition function has constant
term two. Subtracting `log 2` first lets us exponentiate over the rationals.
-/

section
set_option autoImplicit false
open PowerSeries
noncomputable section

/-- The partition function per site with rational coefficients,
`𝒵 = 2 exp(P - log 2) = 2 exp(-(3/2) log(1 - z²) + F) ∈ ℚ⟦z⟧`. -/
def combQI_ZQ : ℚ⟦X⟧ := C (2 : ℚ) * ((PowerSeries.exp ℚ).subst artMerPQ : ℚ⟦X⟧)

/-- **The partition function per site** `𝒵 = 2 G / (1 - z²)^{3/2} = e^P ∈ ℂ⟦z⟧`. -/
def combQI_Z : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) combQI_ZQ

end

end

end Ising3D
