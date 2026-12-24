/- Reading edition
Combines descent, box estimates and localization at primes to prove the cut-out-in-weight
reduction statement under the assumed input hypotheses.
-/

import P.Varieties.I.IntegralOrbitIngredientList
import P.Varieties.I.ImportedModelStructuralLemmas
import P.Varieties.C.CompleteIntersectionAfterClearing

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2.W

theorem cutOutInWeight_of_imports : DirectionsIncluded → SmoothHypersurfaces2.Vojta.ArithmeticComputability2 → SmoothnessLaws → localizedPrimeAtPoint → CutOutInWeight2 := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (primeEmbedding2.isPrime_and_saturated hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := ChartIdealSaturation.exists_generic_point4 I
  exact primeEmbedding2.completeIntersection_of_model o.sat o.gen o.saturation6 hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end ProjectiveVarieties2.W
