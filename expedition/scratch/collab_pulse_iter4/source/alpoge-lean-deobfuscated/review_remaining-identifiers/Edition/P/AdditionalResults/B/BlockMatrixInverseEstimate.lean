/- Reading edition
Shows that under weighted bounds on correction matrices D, H and Ψ, the matrix 1 + D is
invertible on the domain and a block matrix product has entries bounded by 4.
-/

import P.AdditionalResults.W.WeightedAnalyticBoundCalculus

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g M : ℕ} {w w' : Point3 g → ℝ} {f f' : Point3 g → ℂ} {n n' a b c : ℤ} {F F' : Point3 g → CoordinateFamily g} {v : Point3 g}

namespace EuclideanPlane

variable (tm : TM)
include tm

theorem block_product_bounds {D H Ψ : Point3 g → CoordinateFamily g} (hD : EntrywiseScaledBound (-15) 0 (-1) D) (hH : EntrywiseScaledBound (-14) (-1) (-1) H) (hΨ : EntrywiseScaledBound (-15) 0 0 Ψ) :
    (∀ v ∈ LevelFunction g, (1 + D v).det ≠ 0) ∧ ∀ i j, AdmissibleSubspaceSequence (fun _ => 4) fun v : Point3 g =>
      ((fromBlocks 1 (sym v) 0 1 : MatrixFamily g ℂ) * (fromBlocks 1 0 (H v) 1 : MatrixFamily g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : MatrixFamily g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : MatrixFamily g ℂ)) i j := by
  have N := (bound_constants g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : EntrywiseScaledBound (-1) 0 0 D) i j
  have A' : EntrywiseScaledBound 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ levelBoundConstant g by linarith
  have τ : EntrywiseScaledBound 3 0 1 (sym (g := g)) := .of_const_mul_le tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : EntrywiseScaledBound 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, sym_apply_comm2 _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : EntrywiseScaledBound (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : EntrywiseScaledBound (-10) 0 0 _)
  have U : EntrywiseScaledBound (-10) 0 (-1) _ := τ.mul tm hH
  have H' : EntrywiseScaledBound (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : EntrywiseScaledBound 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : EntrywiseScaledBound 0 0 0 _ := (((τ.mul tm hD.T : EntrywiseScaledBound (-4) 0 0 _).sub2 tm (hΨ.le tm) : EntrywiseScaledBound (-3) 0 0 _).sub2 tm (U.mul tm σ) :
    EntrywiseScaledBound (-2) 0 0 _).add tm ((R.le tm : EntrywiseScaledBound (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : EntrywiseScaledBound 0 0 0 _ := H'.mul tm A'
  have c₄ : EntrywiseScaledBound 0 0 0 _ := (((hD.T.up' tm).le tm : EntrywiseScaledBound (-7) 0 0 _).sub2 tm ((hH.mul tm σ : EntrywiseScaledBound (-9) (-1) 0 _).up' tm) :
    EntrywiseScaledBound (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ LevelFunction g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v hWitness S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v hWitness))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v hWitness => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v hWitness (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : CoordinateFamily g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v hWitness => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v hWitness (_ + _), transpose_add, transpose_one]
    noncomm_ring

end EuclideanPlane
end GrowthBounds.P
