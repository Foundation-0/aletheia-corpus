import AbcConjecture.NumberFields.AllDegrees.Lattice

namespace AbcNumberFields.DegreeFree
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private lemma inner_gramSchmidt_self_eq {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidt ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b i]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hk).ne', mul_zero]

private lemma inner_gramSchmidtNormed_self_eq {d : ℕ} (b : Fin d → E) (i : Fin d) :
    ⟪gramSchmidtNormed ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ := by
  rw [gramSchmidtNormed, real_inner_smul_left, inner_gramSchmidt_self_eq]
  rcases eq_or_ne ‖gramSchmidt ℝ b i‖ 0 with h | h
  · simp [h]
  · simp only [RCLike.ofReal_real_eq_id, id]
    field_simp

theorem abs_det_inner_gramSchmidtNormed {d : ℕ} (b : Fin d → E) :
    |(Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).det| = ∏ i, ‖gramSchmidt ℝ b i‖ := by
  have hlow : (Matrix.of fun j i => ⟪gramSchmidtNormed ℝ b i, b j⟫_ℝ).IsLowerTriangular := by
    intro j i hji
    have hlt : j < i := hji
    simp only [Matrix.of_apply, gramSchmidtNormed, real_inner_smul_left,
      gramSchmidt_inv_triangular ℝ b hlt, mul_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  simp only [Matrix.of_apply, inner_gramSchmidtNormed_self_eq]
  exact abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)

end AbcNumberFields.DegreeFree
