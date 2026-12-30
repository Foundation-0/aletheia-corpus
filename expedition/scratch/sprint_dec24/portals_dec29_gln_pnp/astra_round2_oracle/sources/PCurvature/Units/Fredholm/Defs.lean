import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.PowerSeries.Derivative

namespace PCurvatureTheory.Diag.Fredholm
variable {K I : Type*} [NormedField K]

def Below (ε C : ℝ) (f : PowerSeries K) : Prop := ∀ m, ‖PowerSeries.coeff m f‖ ≤ C * ε ^ m

noncomputable def act (A : I → I → K) (u : I → K) (i : I) : K := ∑' k, A i k * u k

end PCurvatureTheory.Diag.Fredholm
