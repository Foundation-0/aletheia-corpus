import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.HodgeFrame

noncomputable section
namespace SiegelZilberPink.Intertwine
open Matrix Complex
variable {g : ℕ}

private theorem omL_bar_mul_omR_eq_sub (τ : Pt g) : omL (bar τ) * omR τ = τ - bar τ := by
  simp [omL, omR, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem inv_mul_sub_bar {τ : Pt g} (h : τ ∈ siegel g) : (τ - bar τ)⁻¹ * (τ - bar τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have hyy : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - bar τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← omL_bar_mul_omR_eq_sub, HodgeFrame.omL_bar_mul_omR_eq_two_I_smul_im, Matrix.smul_mul, Matrix.mul_smul, hyy, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem toC_sliceRealPart_mul_omR (τ₀ s : Pt g) :
    toC (sliceRealPart τ₀ s) * omR τ₀ = omR (bar τ₀) * (s * (τ₀ - bar τ₀)) := by
  rw [HodgeFrame.toC_sliceRealPart, Matrix.add_mul, HodgeFrame.map_conj_xi]
  simp only [xi, Matrix.mul_assoc, HodgeFrame.omL_mul_omR_self, Matrix.mul_zero, add_zero, omL_bar_mul_omR_eq_sub]

private theorem one_add_sliceRealPart_mul_omR {τ₀ s : Pt g} (h : τ₀ ∈ siegel g)
    (hd : ((τ₀ - bar τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + sliceRealPart τ₀ s) * omR τ₀ = omR (siegelChartInverse τ₀ s) * (1 + s * (τ₀ - bar τ₀)) := by
  have h1 := inv_mul_sub_bar h
  have h2 : ((τ₀ - bar τ₀)⁻¹ + s)⁻¹ * ((τ₀ - bar τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - bar τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - bar τ₀)) = τ₀ - bar τ₀ := by
    have : 1 + s * (τ₀ - bar τ₀) = ((τ₀ - bar τ₀)⁻¹ + s) * (τ₀ - bar τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : siegelChartInverse τ₀ s * (1 + s * (τ₀ - bar τ₀)) = τ₀ + bar τ₀ * (s * (τ₀ - bar τ₀)) := by
    rw [siegelChartInverse, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [HodgeFrame.toC_add, HodgeFrame.toC_one, Matrix.add_mul, Matrix.one_mul, toC_sliceRealPart_mul_omR]
  simp only [omR, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem complexStructure_siegelChartInverse_mul {τ₀ : Pt g} (h : τ₀ ∈ siegel g) {s : Pt g} (hs : s ∈ disc τ₀) :
    cx (siegelChartInverse τ₀ s) * (1 + sliceRealPart τ₀ s) = (1 + sliceRealPart τ₀ s) * cx τ₀ := by
  obtain ⟨hu, -, hd⟩ := (L6_holds g τ₀ h).2.1 s hs
  have key := one_add_sliceRealPart_mul_omR h hd
  apply HodgeFrame.eq_of_toC_mul_omR_eq h
  have lhs : toC (cx (siegelChartInverse τ₀ s) * (1 + sliceRealPart τ₀ s)) * omR τ₀ =
      I • (omR (siegelChartInverse τ₀ s) * (1 + s * (τ₀ - bar τ₀))) := by
    rw [HodgeFrame.toC_mul, Matrix.mul_assoc, key, ← Matrix.mul_assoc, HodgeFrame.complexStructure_mul_omR hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + sliceRealPart τ₀ s) * cx τ₀) * omR τ₀ =
      I • (omR (siegelChartInverse τ₀ s) * (1 + s * (τ₀ - bar τ₀))) := by
    rw [HodgeFrame.toC_mul, Matrix.mul_assoc, HodgeFrame.complexStructure_mul_omR h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end SiegelZilberPink.Intertwine
