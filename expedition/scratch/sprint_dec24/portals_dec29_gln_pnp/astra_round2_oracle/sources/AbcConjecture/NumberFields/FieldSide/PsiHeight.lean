import AbcConjecture.NumberFields.FieldSide.Statements

namespace AbcNumberFields.F
open NumberField

theorem height_two_div_add_one_sub_one_le (hL : HeightLaws) (F : Type) [Field F] [NumberField F] (y : F) :
    AbcVojtaHyperbolicity.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ AbcVojtaHyperbolicity.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith

theorem psiHeightOf : PsiHeightOf := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have hX1' : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, hYd⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : AbcVojtaHyperbolicity.ht Y ≤ AbcVojtaHyperbolicity.ht X + 3 * Real.log 2 := hYd ▸ height_two_div_add_one_sub_one_le hL F X
  have hpsi : psi X = -(Y ^ 2) + 1 := by
    rw [hYd]; simp only [psi]; field_simp; ring
  have hY2 : Y ^ 2 = -(psi X) + 1 := by rw [hpsi]; ring
  have hY1 : Y + 1 = 2 * (X + 1)⁻¹ := by rw [hYd]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [hY1]; field_simp; ring
  have hXle : AbcVojtaHyperbolicity.ht X ≤ AbcVojtaHyperbolicity.ht Y + 3 * Real.log 2 := hXY ▸ height_two_div_add_one_sub_one_le hL F Y
  have S := (hL F Y).2.2.2.1
  have U1 := (hL F (-(Y ^ 2))).1
  have U2 := (hL F (Y ^ 2)).2.2.2.2
  have V1 := (hL F (-(psi X))).1
  have V2 := (hL F (psi X)).2.2.2.2
  rw [← hpsi] at U1
  rw [← hY2] at V1
  constructor <;> linarith

end AbcNumberFields.F
