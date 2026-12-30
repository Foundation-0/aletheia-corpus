import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.HodgeFrame

noncomputable section
namespace SiegelZilberPink.SymplecticAnti
open Matrix Complex SiegelZilberPink.HodgeFrame
variable {g : ℕ}

theorem transpose_omR {σ : Pt g} (hσ : σ.IsSymm) : (omR σ)ᵀ = -(omL σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [omR, omL, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem transpose_omL {σ : Pt g} (hσ : σ.IsSymm) : (omL σ)ᵀ = -(J (Fin g) ℂ * omR σ) := by
  ext i j
  rcases i with i | i <;>
    simp [omR, omL, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem isSymplecticLie_frame {σ t : Pt g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (omR σ * t * omL σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (omR σ * t * omL σ) = 0 := by
  rw [transpose_mul, transpose_mul, transpose_omR hσ, transpose_omL hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem map_conj_smul {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem isSymplecticLie_sliceRealPart {τ₀ : Pt g} (h : τ₀ ∈ siegel g) {s : Pt g} (hs : s.IsSymm) : IsSymplecticLie (sliceRealPart τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (bar τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (sliceRealPart τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * sliceRealPart τ₀ s = 0
  apply toC_injective
  have e1 := isSymplecticLie_frame hb hs
  have e2 := isSymplecticLie_frame hτ hs'
  rw [← map_conj_xi] at e2
  have hz : toC (0 : Mat g ℝ) = 0 := by ext i j; simp [toC]
  rw [toC_add, toC_mul, toC_mul, toC_transpose, toC_J, toC_sliceRealPart, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have e1' : (xi τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * xi τ₀ s = 0 := e1
  calc _ = ((xi τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * xi τ₀ s) +
        (((xi τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (xi τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [e1', e2, add_zero]

theorem sliceRealPart_mem_anti_of_mem_siegel {τ₀ : Pt g} (h : τ₀ ∈ siegel g) (s : Pt g) : sliceRealPart τ₀ s ∈ anti τ₀ := by
  rw [anti, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply toC_injective
  have hz : toC (0 : Mat g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := toC_cx_mul_xi h s
  have c2 := xi_mul_toC_cx h s
  have c3 : toC (cx τ₀) * (xi τ₀ s).map (starRingEnd ℂ) = I • (xi τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, map_conj_toC, map_conj_smul] at this
    simpa using this
  have c4 : (xi τ₀ s).map (starRingEnd ℂ) * toC (cx τ₀) = (-I) • (xi τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, map_conj_toC, map_conj_smul] at this
    simpa using this
  rw [toC_add, toC_mul, toC_mul, toC_sliceRealPart, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, c3, c4]
  simp only [neg_smul]
  abel

theorem omL_bar_mul_toC_mul_omR_eq_zero {τ₀ : Pt g} (h : τ₀ ∈ siegel g) {Y : Mat g ℝ} (hY : Y ∈ anti τ₀) :
    omL (bar τ₀) * toC Y * omR τ₀ = 0 := by
  rw [anti, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (cx τ₀) * toC Y = -(toC Y * toC (cx τ₀)) := by
    rw [← toC_mul, ← toC_mul, eq_neg_iff_add_eq_zero, ← toC_add, hY]
    ext i j; simp [toC]
  have e1 : omL (bar τ₀) * (toC (cx τ₀) * toC Y) * omR τ₀ = I • (omL (bar τ₀) * toC Y * omR τ₀) := by
    rw [← Matrix.mul_assoc, omL_bar_mul_toC_cx h]
    simp only [Matrix.smul_mul]
  have e2 : omL (bar τ₀) * (toC (cx τ₀) * toC Y) * omR τ₀ =
      -(I • (omL (bar τ₀) * toC Y * omR τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, complexStructure_mul_omR h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have e3 : (2 * I) • (omL (bar τ₀) * toC Y * omR τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp e3).resolve_left (by simp [Complex.I_ne_zero])

theorem existsUnique_sliceRealPart {τ₀ : Pt g} (h : τ₀ ∈ siegel g) {Y : Mat g ℝ} (hY : Y ∈ anti τ₀)
    (hS : IsSymplecticLie Y) : ∃! s : Pt g, s.IsSymm ∧ sliceRealPart τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have hdet : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have hysym : y.IsSymm := hτ.map _
  set y' : Pt g := y.map ofReal with hy'
  set W : Pt g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hWy : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ hdet, Matrix.map_one _ ofReal_zero ofReal_one]
  have hyW : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : omR τ₀ * W * omL (bar τ₀) - omR (bar τ₀) * W * omL τ₀ = (2 * I) • 1 := split h
  have hz0 : omL (bar τ₀) * (toC Y * omR τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact omL_bar_mul_toC_mul_omR_eq_zero h hY
  have hYR : omR (bar τ₀) * (W * (omL τ₀ * (toC Y * omR τ₀))) = -((2 * I) • (toC Y * omR τ₀)) := by
    have := congrArg (· * (toC Y * omR τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hz0, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have hYT : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [toC_add, toC_mul, toC_mul, toC_transpose, toC_J] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have hWT : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, hysym.eq]
  have hMT : (omL τ₀ * toC Y * omR τ₀)ᵀ = omL τ₀ * toC Y * omR τ₀ := by
    rw [transpose_mul, transpose_mul, transpose_omR hτ, transpose_omL hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hJJ : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, hYT, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), hJJ, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (omL τ₀ * toC Y * omR τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, hWT, hMT]
    simp only [Matrix.mul_assoc]
  · apply eq_of_toC_mul_omR_eq h
    rw [toC_sliceRealPart, map_conj_xi, Matrix.add_mul]
    simp only [xi, Matrix.mul_assoc, omL_mul_omR_self, Matrix.mul_zero, add_zero]
    have hLR : omL (bar τ₀) * omR τ₀ = (2 * I) • y' := omL_bar_mul_omR_eq_two_I_smul_im τ₀
    rw [hLR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hWy, Matrix.mul_one, hYR,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have hsw : omL τ₀ * toC (sliceRealPart τ₀ s') * omR τ₀ = (4 : ℂ) • (y' * s' * y') := sandwich τ₀ s'
    rw [hs'] at hsw
    rw [hsw, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], hWy, hyW,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end SiegelZilberPink.SymplecticAnti
