import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure

noncomputable section
namespace SiegelZilberPink.HodgeFrame
open Matrix Complex
variable {g : ℕ}

theorem toC_mul (A B : Mat g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem toC_add (A B : Mat g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem toC_sub (A B : Mat g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem toC_one : toC (1 : Mat g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem toC_transpose (A : Mat g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem toC_J : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem toC_injective : Function.Injective (toC : Mat g ℝ → Mat g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem map_conj_toC (A : Mat g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem bar_bar (τ : Pt g) : bar (bar τ) = τ := by
  ext i j; simp [bar]

theorem map_conj_omR (τ : Pt g) : (omR τ).map (starRingEnd ℂ) = omR (bar τ) := by
  ext i j; rcases i with i | i <;> simp [omR, bar]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem map_conj_omL (τ : Pt g) : (omL τ).map (starRingEnd ℂ) = omL (bar τ) := by
  ext i j; rcases j with j | j <;> simp [omL, bar]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem omL_mul_omR_self (τ : Pt g) : omL τ * omR τ = 0 := by
  simp [omL, omR, fromCols_mul_fromRows]

theorem omL_bar_mul_omR_eq_two_I_smul_im (τ : Pt g) : omL (bar τ) * omR τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [omL, omR, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [bar, Complex.ext_iff]; ring

theorem omL_mul_omR_bar_eq_neg_two_I_smul_im (τ : Pt g) : omL τ * omR (bar τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [omL, omR, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [bar, Complex.ext_iff]; ring

private theorem map_conj_toC_mul {κ : Type} [Fintype κ] (A : Mat g ℝ) (M : Matrix (SymplecticIndex g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, map_conj_toC]

private theorem map_conj_smul {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem im_inv_mul {τ : Pt g} (h : τ ∈ siegel g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem mul_im_inv {τ : Pt g} (h : τ ∈ siegel g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem bar_eq (τ : Pt g) : bar τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [bar, Complex.ext_iff]; ring

theorem split {τ : Pt g} (h : τ ∈ siegel g) :
    omR τ * ((τ.map im)⁻¹).map ofReal * omL (bar τ) -
      omR (bar τ) * ((τ.map im)⁻¹).map ofReal * omL τ = (2 * I) • 1 := by
  have hWY := im_inv_mul h
  have hYW := mul_im_inv h
  have hYW' : ∀ M : Pt g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [omR, omL, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [bar_eq τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, hYW', Matrix.mul_one, smul_zero] <;> abel

theorem complexStructure_mul_omR {τ : Pt g} (h : τ ∈ siegel g) : toC (cx τ) * omR τ = I • omR τ :=
  (((L1_holds g).1 τ h).2.2.2.2 (cx τ)).2 rfl

theorem complexStructure_mul_omR_bar {τ : Pt g} (h : τ ∈ siegel g) : toC (cx τ) * omR (bar τ) = (-I) • omR (bar τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (complexStructure_mul_omR h)
  simp only [map_conj_toC_mul, map_conj_smul, map_conj_omR, Complex.conj_I] at e
  exact e

theorem omL_bar_mul_toC_cx {τ : Pt g} (h : τ ∈ siegel g) : omL (bar τ) * toC (cx τ) = I • omL (bar τ) := by
  have key : (2 * I) • (omL (bar τ) * toC (cx τ)) = (2 * I) • (I • omL (bar τ)) := by
    rw [← Matrix.mul_one (omL (bar τ) * toC (cx τ)), ← Matrix.mul_smul, ← split h]
    have e1 : omL (bar τ) * toC (cx τ) * (omR τ * ((τ.map im)⁻¹).map ofReal * omL (bar τ)) =
        I • ((2 * I) • omL (bar τ)) := by
      rw [show omL (bar τ) * toC (cx τ) * (omR τ * ((τ.map im)⁻¹).map ofReal * omL (bar τ)) =
        omL (bar τ) * (toC (cx τ) * omR τ) * ((τ.map im)⁻¹).map ofReal * omL (bar τ) by
          simp only [Matrix.mul_assoc]]
      rw [complexStructure_mul_omR h, Matrix.mul_smul, omL_bar_mul_omR_eq_two_I_smul_im, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, mul_im_inv h]; simp
    have e2 : omL (bar τ) * toC (cx τ) * (omR (bar τ) * ((τ.map im)⁻¹).map ofReal * omL τ) = 0 := by
      rw [show omL (bar τ) * toC (cx τ) * (omR (bar τ) * ((τ.map im)⁻¹).map ofReal * omL τ) =
        omL (bar τ) * (toC (cx τ) * omR (bar τ)) * ((τ.map im)⁻¹).map ofReal * omL τ by
          simp only [Matrix.mul_assoc]]
      rw [complexStructure_mul_omR_bar h, Matrix.mul_smul, omL_mul_omR_self]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem omL_mul_toC_cx {τ : Pt g} (h : τ ∈ siegel g) : omL τ * toC (cx τ) = (-I) • omL τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (omL_bar_mul_toC_cx h)
  simp only [Matrix.map_mul, map_conj_toC, map_conj_smul, map_conj_omL, bar_bar,
    Complex.conj_I] at e
  exact e

theorem eq_of_toC_mul_omR_eq {τ : Pt g} (h : τ ∈ siegel g) {A B : Mat g ℝ}
    (hAB : toC A * omR τ = toC B * omR τ) : A = B := by
  have hc : toC A * omR (bar τ) = toC B * omR (bar τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [map_conj_toC_mul, map_conj_omR] at e
    exact e
  apply toC_injective
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem toC_sliceRealPart (τ s : Pt g) : toC (sliceRealPart τ s) = xi τ s + (xi τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, sliceRealPart, Complex.add_conj]

theorem map_conj_xi (τ s : Pt g) :
    (xi τ s).map (starRingEnd ℂ) = omR τ * s.map (starRingEnd ℂ) * omL τ := by
  simp only [xi, Matrix.map_mul, map_conj_omR, map_conj_omL, bar_bar]

theorem sandwich (τ s : Pt g) : omL τ * toC (sliceRealPart τ s) * omR τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [toC_sliceRealPart, map_conj_xi, Matrix.mul_add, Matrix.add_mul]
  have e1 : omL τ * xi τ s * omR τ =
      (omL τ * omR (bar τ)) * s * (omL (bar τ) * omR τ) := by simp only [xi, Matrix.mul_assoc]
  have e2 : omL τ * (omR τ * s.map (starRingEnd ℂ) * omL τ) * omR τ =
      (omL τ * omR τ) * s.map (starRingEnd ℂ) * (omL τ * omR τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, omL_mul_omR_self, omL_mul_omR_bar_eq_neg_two_I_smul_im, omL_bar_mul_omR_eq_two_I_smul_im]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem toC_cx_mul_xi {τ : Pt g} (h : τ ∈ siegel g) (s : Pt g) : toC (cx τ) * xi τ s = (-I) • xi τ s := by
  simp only [xi, ← Matrix.mul_assoc, complexStructure_mul_omR_bar h, Matrix.smul_mul]

theorem xi_mul_toC_cx {τ : Pt g} (h : τ ∈ siegel g) (s : Pt g) : xi τ s * toC (cx τ) = I • xi τ s := by
  simp only [xi, Matrix.mul_assoc, omL_bar_mul_toC_cx h, Matrix.mul_smul]

theorem xi_add (τ s t : Pt g) : xi τ (s + t) = xi τ s + xi τ t := by
  simp only [xi, Matrix.mul_add, Matrix.add_mul]

theorem xi_smul (τ s : Pt g) (c : ℂ) : xi τ (c • s) = c • xi τ s := by
  simp only [xi, Matrix.mul_smul, Matrix.smul_mul]

end SiegelZilberPink.HodgeFrame
