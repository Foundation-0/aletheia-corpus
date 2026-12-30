import ForMathlib.CatZeroCone.Associativity

open Set NNReal CatZeroCone RealInnerProductSpace

namespace EuclideanCone

variable {X : Type*} [CatZeroCone X] {n n' x y z : X}

def IsOpposite (n n' : X) : Prop := n ∔ n' = 0

def Splits (n n' z : X) : Prop := ⟪z, n⟫ + ⟪z, n'⟫ = 0

theorem IsOpposite.symm (h : IsOpposite n n') : IsOpposite n' n := (coneAdd_comm n' n).trans h

theorem IsOpposite.norm_eq (h : IsOpposite n n') : ‖n'‖ = ‖n‖ :=
  calc ‖n'‖ = dist n (n ∔ n') := (dist_self_coneAdd n n').symm
    _ = ‖n‖ := by rw [h, norm_def]

theorem IsOpposite.smul (h : IsOpposite n n') (a : ℝ≥0) : IsOpposite (a • n) (a • n') := by
  rw [IsOpposite, ← smul_coneAdd, h, smul_zero]

theorem IsOpposite.inner_add_inner_nonpos (h : IsOpposite n n') (z : X) : ⟪z, n⟫ + ⟪z, n'⟫ ≤ 0 := by
  simpa only [show n ∔ n' = 0 from h, inner_zero_right] using inner_add_inner_le z n n'

theorem IsOpposite.splits_of_dist_le (h : IsOpposite n n') (le : dist y n' ≤ ‖y ∔ n‖) :
    Splits n n' y := by
  have dist_sq : dist y n' ^ 2 ≤ ‖y ∔ n‖ ^ 2 := by gcongr
  rw [dist_sq_eq, norm_coneAdd_sq, h.norm_eq] at dist_sq
  exact (h.inner_add_inner_nonpos y).antisymm (by linarith)

theorem Splits.symm (h : Splits n n' z) : Splits n' n z := (add_comm _ _).trans h

theorem Splits.inner_eq_neg (h : Splits n n' z) : ⟪z, n'⟫ = -⟪z, n⟫ := eq_neg_of_add_eq_zero_right h

theorem IsOpposite.splits_left (h : IsOpposite n n') : Splits n n' n := by
  rw [Splits, inner_self, ← inner_self_coneAdd, h, inner_zero_right]

theorem IsOpposite.splits_right (h : IsOpposite n n') : Splits n n' n' := h.symm.splits_left.symm

theorem IsOpposite.inner_eq_neg_norm_sq (h : IsOpposite n n') : ⟪n, n'⟫ = -‖n‖ ^ 2 := by
  rw [h.splits_left.inner_eq_neg, inner_self]

namespace Splits

theorem smul (hz : Splits n n' z) (a : ℝ≥0) : Splits n n' (a • z) := by
  rw [Splits, inner_smul_left, inner_smul_left, ← mul_add, hz, mul_zero]

theorem smul_pair (hz : Splits n n' z) (a : ℝ≥0) : Splits (a • n) (a • n') z := by
  rw [Splits, inner_smul_right, inner_smul_right, ← mul_add, hz, mul_zero]

theorem of_inner_le (hz : Splits n n' z) (opposite : IsOpposite x (y ∔ n'))
    (le : ⟪z, n⟫ ≤ ⟪z, x⟫ + ⟪z, y⟫) : Splits x (y ∔ n') z :=
  (opposite.inner_add_inner_nonpos z).antisymm
    (by linarith [hz.inner_eq_neg, inner_add_inner_le z y n'])

variable (h : IsOpposite n n')
include h

theorem inner_left_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) :
    ⟪n, x ∔ y⟫ = ⟪n, x⟫ + ⟪n, y⟫ := by
  have nonpos := h.inner_add_inner_nonpos (x ∔ y)
  simp only [Splits, inner_comm _ n, inner_comm _ n'] at hx hy nonpos
  linarith [inner_add_inner_le n x y, inner_add_inner_le n' x y]

theorem coneAdd (hx : Splits n n' x) (hy : Splits n n' y) : Splits n n' (x ∔ y) := by
  simp only [Splits, inner_comm _ n, inner_comm _ n', inner_left_coneAdd h hx hy,
    inner_left_coneAdd h.symm hx.symm hy.symm] at hx hy ⊢
  linarith

theorem dist_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) :
    dist (x ∔ n) (y ∔ n) = dist x y :=
  dist_coneAdd_coneAdd_of_inner_eq (inner_left_coneAdd h hx hy)

theorem coneAdd_assoc (hx : Splits n n' x) (hy : Splits n n' y) : x ∔ y ∔ n = x ∔ (y ∔ n) :=
  coneAdd_assoc_of_additive (inner_left_coneAdd h hx hy).le

theorem coneAdd_coneAdd_eq_self (hx : Splits n n' x) : x ∔ n ∔ n' = x := by
  rw [coneAdd_assoc h.symm hx.symm h.splits_left.symm, h, coneAdd_zero]

theorem eq_of_isOpposite (hx : Splits n n' x) (opposite : IsOpposite n x) : n' = x := by
  rw [← hx.coneAdd_coneAdd_eq_self h, opposite.symm, zero_coneAdd]

theorem isOpposite_coneAdd (hx : Splits n n' x) (hy : Splits n n' y) (sum : x ∔ y = n) :
    IsOpposite x (y ∔ n') := by
  rw [IsOpposite, ← coneAdd_assoc h.symm hx.symm hy.symm, sum, h]

end Splits

end EuclideanCone
