/- Reading edition
Shows that complexifying the adjoint matrix commutes with ad, and that frames are
transported by automorphisms and invertible changes of basis. Killing-form Gram
determinants scale by |det u|² and are γ-invariant.
-/

import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.FrameTransport
open Matrix Complex Siegel4 Siegel4.Uniformity2 HermitianTransfer.B
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

theorem ad_map_of_real (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem frame_of_aut {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) {x : Fin n → ℝ} {F : Frame2 L J₀} (f : IsAdaptedFrame2 L J₀ x F) :
    IsAdaptedFrame2 L J₀ (PureShimura2.act2 γ x) (hgZero2 ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (hgZero2 ℂ γ) (of F)
    (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1)).trans f.2.2⟩
  show (ad L ℝ (PureShimura2.act2 γ x)).map ofReal * (hgZero2 ℂ γ * of F) = I • (hgZero2 ℂ γ * of F)
  rw [ad_map_of_real, show (fun i => ((PureShimura2.act2 γ x i : ℝ) : ℂ)) = hgZero2 ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [PureShimura2.act2, mulVec, dotProduct], ← Matrix.mul_assoc, ← cast_matrix_intertwines_ad h, Matrix.mul_assoc, ← ad_map_of_real, f.2.1,
    Matrix.mul_smul]

theorem mul_right3 {x : Fin n → ℝ} {F : Frame2 L J₀} (f : IsAdaptedFrame2 L J₀ x F) {u : Matrix (Fin (complexDimension2 L J₀)) (Fin (complexDimension2 L J₀)) ℂ}
    (h : u.det ≠ 0) : IsAdaptedFrame2 L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem cancel_left_of_full_rank {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact matrix_ext_of_dot_mul_vec fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem blockMinGram {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * killingMatrix2 L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * killingMatrix2 L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * killingMatrix2 L ℂ * (F * u) = uᴴ * (Fᴴ * killingMatrix2 L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem killing_form_invariant {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (hgZero2 ℂ γ * F)ᴴ * killingMatrix2 L ℂ * (hgZero2 ℂ γ * F) = Fᴴ * killingMatrix2 L ℂ * F := by
  conv_rhs => rw [← cast_matrix_preserves_killing h]
  rw [conjTranspose_mul, show (hgZero2 ℂ γ)ᴴ = (hgZero2 ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end HermitianTransfer.FrameTransport
