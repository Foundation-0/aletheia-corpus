/- Reading edition
Transfers a rational intertwining relation between adjoint representations to the real
cast matrices, so the embedding conjugates real adjoint actions correctly.
-/

import P.PureShimura.I.IntertwinerAlgebraAndSubdomainEmbeddings

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
open PureShimura2 PureShimura2.Datum2 Matrix PureShimura2.L PureShimura2.ModularFunctionBounds.logDisc
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem real_ad_intertwine (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : Vec2 H.n ℝ) : ad D.L ℝ (realMatrix φ *ᵥ x) * realMatrix φ = realMatrix φ * ad H.L ℝ x := by
  induction (mem_realSpan_top : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← a, ratMatrixToReal_mul]
  | zero => simp [ad_zero]
  | add x z _ _ a b => rw [mulVec_add, ad_add, ad_add, intertwines_add a b]
  | smul c x _ a => rw [mulVec_smul, ad_smul, ad_smul, intertwines_smul c a]
end PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
