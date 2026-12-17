/- Reading edition
Packages a backward orbit tower with scaling depths, a specialization to ultraproduct
orbit points preserving homogeneous relations, and smallness of designated elements.
-/

import P.AdditionalResults.P.ProjectivePlaceMassEstimates
import P.AdditionalResults.M.MixedIntersectionNumbersOfFinsets
import P.AdditionalResults.Q.QuotientSystemsOrbitDescent
import P.AdditionalResults.O.OrbitDerivationFieldData
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

namespace OrbitDerivationData
variable {S : Scheme2 Qbar} {Ω : Type} [Field Ω] [Algebra Qbar Ω] (T : OrbitDerivationData S Ω)
end OrbitDerivationData

structure TowerConstants2 (S : Scheme2 Qbar) (x : S.ι → Qbar) (σ : InfiniteDepthScaling) (Ω : Type) [Field Ω] [Algebra Qbar Ω] extends OrbitDerivationData S Ω where
  n : σ.I → ℕ
  cmp : σ.IsComparableToPower S.d n
  e : σ.CoordinateFamily Ω
  mem : ∀ u i, w u i ∈ e.O
  val : ∀ u i, e.val (w u i) = σ.iteratePoint S x (fun j => n j - u) i
  faithful : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.iteratePoint S x n) P = 0 → aeval (w 0) P = 0
  small : ∀ z ∈ Z, σ.Small2 (e.val z)

end
end BoundContext
