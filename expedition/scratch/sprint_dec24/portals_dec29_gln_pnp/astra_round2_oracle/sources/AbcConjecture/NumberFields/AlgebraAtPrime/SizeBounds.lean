import AbcConjecture.NumberFields.AlgebraAtPrime.Statement

namespace AbcNumberFields.A
open AbcNumberFields.UniformInequality

theorem sizeBounds : SizeBounds := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = TT m * (l + s + 1) + GG d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : kA d r s l m κ = 100 * (Q * X) := by rw [kA, hX, hQ]; ring
  have hK : koszulDeg r s l m = 36 * (r ^ 4 * (TT m * (l + s))) := by rw [koszulDeg]; ring
  have hG : κ + 1 ≤ GG d κ (d + 1) := by
    rw [GG]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : GG d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h24 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4Q : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have hQX : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have hXQ : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : TT m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have hKQ : r ^ 4 * (TT m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ h4Q)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end AbcNumberFields.A
