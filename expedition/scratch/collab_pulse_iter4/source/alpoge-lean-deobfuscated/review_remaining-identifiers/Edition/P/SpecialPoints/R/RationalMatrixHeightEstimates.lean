/- Reading edition
Combines rational product, determinant, and inverse height estimates with a
selected-column construction to obtain an inner inverse of explicitly bounded height.
-/

import P.SpecialPoints.R.RationalBoundsAndUniformTransfer
import P.PureShimura.E.EffectiveBoundAssemblyForExtensionData
import P.SpecialPoints.R.RationalInnerInversesAndApproximation

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.HeightLinearAlgebra.Q
open Matrix PureShimura2 PureShimura2.L
open GrowthBounds (ScaleAtLeast65536 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem height_at_most_inv2 (h : HeightAtMost2 B q) : HeightAtMost2 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem height_at_most_prod {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, HeightAtMost2 B (f i)) : HeightAtMost2 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact heightAtMost_mul (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ScaleAtLeast65536 R) (l : Fintype.card κ ≤ R) (h : matrixTracedHeight j R M)
include g l h
theorem traced_height_det : tracedHeight (j + 5) R M.det := by
  rw [det_apply]
  refine tracedHeight.sum2 g (Fintype.card_perm (α := κ) ▸ (Le.pairSub l).factorial3) fun σ => ?_
  have : tracedHeight (j + 2) R (∏ i, M (σ i) i) := ⟨_, height_at_most_prod _ fun i => (h _ i).outputMatrix g, Le.pow (fun _ => le_rfl) (.pairSub l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.neg2
theorem matrix_traced_height_inv : matrixTracedHeight (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine matrixTracedHeight.smul ((traced_height_det g l h).imp fun _ a => ⟨height_at_most_inv2 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ traced_height_det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [tracedHeight.one2, tracedHeight.ite6 False tracedHeight.one2, h u v]
end
theorem ratio_scalar_descends : PureShimura2.CommutantLifting.PseudoInverseHeightBound := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := exists_bounded_inner_inverse A
  have m : ∀ j, matrixTracedHeight j R (A.submatrix id f) := fun j x y => .pairSub (h _ _) le_rfl
  have t : ∀ j, matrixTracedHeight j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => tracedHeight.heightAtMost_E_succ (k := 0) g (matrixTracedHeight.mul g (l.trans lb) (matrixTracedHeight.mul g (l.trans lb) (fun x y => matrixTracedHeight.one2 x (f y))
    (matrix_traced_height_inv g (l.trans lb) (matrixTracedHeight.mul g la (t 0) (m 0)))) (t _) x y)⟩
end PureShimuraBounds2.B.HeightLinearAlgebra.Q
