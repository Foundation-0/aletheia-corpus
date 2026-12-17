/- Reading edition
Proves elementary numerical facts about the reduced-domain constant and tower parameters.
It also shows that symmetrization is linear and that diagonal imaginary parts are positive
and scaled at least one on the domain.
-/

import P.AdditionalResults.T.ThetaMomentAndDerivativeIdentities

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g M : ℕ} {w w' : Point3 g → ℝ} {f f' : Point3 g → ℂ} {n n' a b c : ℤ} {F F' : Point3 g → CoordinateFamily g} {v : Point3 g}

namespace EuclideanPlane

theorem two_mul_add_sixteen_le_const (g : ℕ) : 2 * g + 16 ≤ levelBoundConstant g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem bound_constants (g : ℕ) : (2 : ℝ) * g ≤ levelBoundConstant g ∧ (16 : ℝ) ≤ levelBoundConstant g := by
  have := two_mul_add_sixteen_le_const g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem cellsFromWires (h : BoxInputIndex g M) : slotDegree 2 (g + 8) ≤ M / 2 ∧ levelBoundConstant g ^ 16 ≤ M / 2 := by
  have a : slotDegree 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (slotDegree 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [levelBoundConstant, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem sym_apply_comm2 (v : Point3 g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def symLinearMap : Point3 g →ₗ[ℂ] CoordinateFamily g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem diag_im_pos_and_scaled_ge_one (hWitness : v ∈ LevelFunction g) (i : Fin g) : 0 < coordFunction v i i ∧ 1 ≤ (levelBoundConstant g : ℝ) ^ (2 : ℤ) * coordFunction v i i ^ 2 := by
  have h := hWitness.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(bound_constants g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end EuclideanPlane
end GrowthBounds.P
