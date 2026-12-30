import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.HodgeFrame

noncomputable section
namespace SiegelZilberPink.PositiveForm
open Matrix Complex SiegelZilberPink.HodgeFrame
open scoped ComplexOrder
variable {g : ℕ}

theorem map_ofReal_mul (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem toC_neg (A : Mat g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem conjTranspose_omL_bar (τ : Pt g) : (omL (bar τ))ᴴ = (omL τ)ᵀ := by
  have h := map_conj_omL (bar τ)
  rw [bar_bar] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem J_mul_omR {τ : Pt g} (hτ : τ.IsSymm) : J (Fin g) ℂ * omR τ = -(omL τ)ᵀ := by
  simp [Matrix.J, omR, omL, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem eq_of_mul_omR {τ : Pt g} (h : τ ∈ siegel g) {X X' : Mat g ℂ}
    (h₁ : X * omR τ = X' * omR τ) (h₂ : X * omR (bar τ) = X' * omR (bar τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : Mat g ℂ, (2 * I) • Z = Z * omR τ * ((τ.map im)⁻¹).map ofReal * omL (bar τ) -
      Z * omR (bar τ) * ((τ.map im)⁻¹).map ofReal * omL τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have h2I : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ h2I
  simp only [key, h₁, h₂]


theorem toComplex_form_mul_periodColumn {τ₀ : Pt g} (h : τ₀ ∈ siegel g) (s : Pt g) :
    toC (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)) * omR τ₀ =
      (I • (omL τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (sliceRealPart τ₀ s) = omR (bar τ₀) * s * omL (bar τ₀) +
      omR τ₀ * s.map (starRingEnd ℂ) * omL τ₀ := by
    rw [toC_sliceRealPart, map_conj_xi]
    rfl
  have hYRt : toC (sliceRealPart τ₀ s) * omR τ₀ =
      omR (bar τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (omR τ₀ * _), omL_mul_omR_self, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (omR (bar τ₀) * s), omL_bar_mul_omR_eq_two_I_smul_im]
  have hYR : toC (sliceRealPart τ₀ s) * omR (bar τ₀) =
      omR τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (omR (bar τ₀) * s), omL_mul_omR_self, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (omR τ₀ * _), omL_mul_omR_bar_eq_neg_two_I_smul_im]
  have hYY : toC (sliceRealPart τ₀ s) * toC (sliceRealPart τ₀ s) * omR τ₀ = omR τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, hYRt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hYR]
    simp only [Matrix.mul_assoc]
  have hq : toC (qf τ₀) = -(J (Fin g) ℂ * toC (cx τ₀)) := by
    rw [qf, toC_neg, toC_mul, toC_J]
  rw [toC_mul, toC_sub, toC_one, toC_mul, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hYY,
    ← Matrix.mul_one (omR τ₀), Matrix.mul_assoc (omR τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, complexStructure_mul_omR h, Matrix.mul_smul, J_mul_omR h.1]
  simp

theorem symmetrized_form_mul_omR (τ₀ D : Pt g) :
    ((2 : ℂ) • ((omL (bar τ₀))ᴴ * D * omL (bar τ₀) + ((omL (bar τ₀))ᴴ * D * omL (bar τ₀))ᵀ)) * omR τ₀ =
      (2 : ℂ) • ((omL τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, conjTranspose_omL_bar, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (omL (bar τ₀)), omL_bar_mul_omR_eq_two_I_smul_im,
    Matrix.mul_assoc ((omL (bar τ₀))ᵀ), Matrix.mul_assoc Dᵀ, omL_mul_omR_self, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem smul_one_sub_eq (W y t s : Pt g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem siegelQuadForm_mul_posDef {τ₀ : Pt g} (h : τ₀ ∈ siegel g) {s : Pt g} (hs : s ∈ disc τ₀) :
    (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : Pt g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with hDdef
  set H : Mat g ℂ := (omL (bar τ₀))ᴴ * D * omL (bar τ₀) with hH
  have hyinv : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← map_ofReal_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have hsH : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have hRt : toC (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)) * omR τ₀ = ((2 : ℂ) • (H + Hᵀ)) * omR τ₀ := by
    rw [toComplex_form_mul_periodColumn h, hH, symmetrized_form_mul_omR, hDdef, hsH, Matrix.smul_mul, Matrix.mul_assoc (omL τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, smul_one_sub_eq _ _ _ _ hyinv]
  have hDc : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hHc : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((omL (bar τ₀))ᴴ).map (starRingEnd ℂ) = (omL (bar τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := map_conj_omL (bar τ₀)
    rw [bar_bar] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, hDc, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      conjTranspose_omL_bar, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have hHc' : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, hHc, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun hHc i) j
    have b := congrFun (congrFun hHc' i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)) * omR (bar τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * omR (bar τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) hRt
    simp only [Matrix.map_mul] at this
    rwa [map_conj_toC, map_conj_omR, hFc] at this
  have hE := eq_of_mul_omR h hRt hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply toC_injective
    rw [toC_transpose, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set xc : SymplecticIndex g → ℂ := fun i => (x i : ℂ) with hxc
    have hstar : star xc = xc := by
      funext i
      simp [xc]
    have e1 : ((star x ⬝ᵥ (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        xc ⬝ᵥ (toC (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)) *ᵥ xc) := by
      simp [xc, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have e3 : xc ⬝ᵥ (H *ᵥ xc) = star (omL (bar τ₀) *ᵥ xc) ⬝ᵥ (D *ᵥ (omL (bar τ₀) *ᵥ xc)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, hstar]
    have e2 : xc ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ xc) =
        4 * (star (omL (bar τ₀) *ᵥ xc) ⬝ᵥ (D *ᵥ (omL (bar τ₀) *ᵥ xc))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec xc Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ xc), e3,
        smul_eq_mul]
      ring
    have hu : omL (bar τ₀) *ᵥ xc ≠ 0 := by
      intro hu0
      have hconj : omL τ₀ *ᵥ xc = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (omL (bar τ₀)) xc i
        have hL' := map_conj_omL (bar τ₀)
        rw [bar_bar] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ xc = xc := hstar
        rw [hx'] at this
        simpa using this.symm
      have hsp := split h
      have h0 : ((2 * I) • (1 : Mat g ℂ)) *ᵥ xc = 0 := by
        rw [← hsp, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec xc _ (omL τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have hxc0 : xc = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun hxc0 i
      simpa [xc] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (qf τ₀ * (1 - sliceRealPart τ₀ s * sliceRealPart τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end SiegelZilberPink.PositiveForm
