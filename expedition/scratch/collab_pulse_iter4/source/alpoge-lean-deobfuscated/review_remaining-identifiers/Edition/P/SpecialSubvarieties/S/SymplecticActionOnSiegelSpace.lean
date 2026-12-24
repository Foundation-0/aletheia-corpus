/- Reading edition
Computes block matrix identities for the real symplectic action on symmetric complex
matrices, proves determinants of holomorphic matrix families are holomorphic, and checks
that the action preserves Siegel space.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements

set_option autoImplicit false
noncomputable section
namespace Siegel4.GroupAction2
open Matrix Complex
open Siegel2 (CoordinateFamily MatrixFamily SubFamily act2 den isComplexStructureAt siegelProof hcLe2)
variable {g : ℕ}

theorem map_ofReal_mul3 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_one {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def actionNumerator (u : MatrixFamily g ℝ) (τ : CoordinateFamily g) : CoordinateFamily g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem mul_fromRows (u : MatrixFamily g ℝ) (τ : CoordinateFamily g) : u.map ofReal * fromRows τ (1 : CoordinateFamily g) = fromRows (actionNumerator u τ) (automorphyDenominator u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem fromCols_mul_J_mul_fromRows (A B : CoordinateFamily g) : fromCols A (1 : CoordinateFamily g) * J (Fin g) ℂ * fromRows B (1 : CoordinateFamily g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem sub_conjTranspose_eq {τ : CoordinateFamily g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem differentiable_det {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem symplecticAction_properties (l1 : Siegel2.coefficientNorm2) {u : MatrixFamily g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    IsUnit (automorphyDenominator u τ).det ∧ symplecticAction u τ ∈ siegelProof g ∧ hcLe2 (symplecticAction u τ) = u * hcLe2 τ * u⁻¹ ∧
      ‖(automorphyDenominator u τ).det‖ ^ 2 * ((symplecticAction u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have hInvCancel : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : CoordinateFamily g)) = fromRows τ (1 : CoordinateFamily g) := by
    rw [← Matrix.mul_assoc, ← map_ofReal_mul3, nonsing_inv_mul _ d, map_ofReal_one, Matrix.one_mul]
  have e : (u * hcLe2 τ * u⁻¹).map ofReal * fromRows (actionNumerator u τ) (automorphyDenominator u τ) = I • fromRows (actionNumerator u τ) (automorphyDenominator u τ) := by
    rw [← mul_fromRows, map_ofReal_mul3, map_ofReal_mul3, Matrix.mul_assoc, hInvCancel, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * hcLe2 τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, Siegel2.extendModuli, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * hcLe2 τ * u⁻¹ = Y at e p'
  have hBlockPosDef : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * actionNumerator u τ + Y.toBlocks₂₂.map ofReal * automorphyDenominator u τ = I • automorphyDenominator u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, hSigmaEq, hSigmaIm⟩ : ∃ σ : CoordinateFamily g, actionNumerator u τ = σ * automorphyDenominator u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [map_ofReal_mul3, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← map_ofReal_mul3, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hBlockPosDef.isUnit), map_ofReal_one, one_mul], by ext; simp⟩
  have hFromRows : u.map ofReal * fromRows τ (1 : CoordinateFamily g) = fromRows σ (1 : CoordinateFamily g) * automorphyDenominator u τ := by
    rw [mul_fromRows, fromRows_mul, one_mul, hSigmaEq]
  have q : IsUnit (automorphyDenominator u τ).det := by
    rw [hFromRows, ← Matrix.mul_assoc, mul_fromRows, fromRows_mul] at hInvCancel
    exact isUnit_det_of_left_inverse (congrArg toRows₂ hInvCancel)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show symplecticAction u τ = σ from (congrArg (· * _) hSigmaEq).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : CoordinateFamily g, fromCols A (1 : CoordinateFamily g) * uᵀ.map ofReal = Q * fromCols B (1 : CoordinateFamily g) →
      Q * (σ - B) * automorphyDenominator u τ = τ - A := fun A B Q a => by
    rw [← fromCols_mul_J_mul_fromRows, ← fromCols_mul_J_mul_fromRows, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← hFromRows]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [map_ofReal_mul3, map_ofReal_mul3, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have hTranspose := k τᵀ σᵀ (automorphyDenominator u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose hFromRows)
  have hConjTranspose := k τᴴ σᴴ (automorphyDenominator u τ)ᴴ (by
    have := congrArg conjTranspose hFromRows
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at hTranspose
  have hσ : σ ∈ siegelProof g := ⟨hTranspose.symm, hSigmaIm ▸ hBlockPosDef.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← mul_fromRows, hFromRows, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [sub_conjTranspose_eq h.1, sub_conjTranspose_eq hσ.1, mul_smul_comm, smul_mul_assoc] at hConjTranspose
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) hConjTranspose)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem bounded_theta_action_matrices (l1 : Siegel2.coefficientNorm2) : BoundedThetaActionMatrices := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (graphPoint δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [graphPoint]
    simp only [symplecticAction, automorphyDenominator, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := mul_fromRows 1 τ
    rw [map_ofReal_one, Matrix.one_mul, fromRows_ext_iff] at this
    change actionNumerator 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : CoordinateFamily g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (automorphyDenominator u (Matrix.of x)).det := differentiable_det (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [IsHolomorphicAtIdentity, symplecticAction, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (symplecticAction_properties l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine differentiable_det fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, hSpec⟩ := symplecticAction_properties l1 hu h
    refine ⟨c1, c2, hSpec, fun v _ => ?_⟩
    have := mul_fromRows (v * u) τ
    rw [map_ofReal_mul3, Matrix.mul_assoc, mul_fromRows, ← nonsing_inv_mul_cancel_right _ (actionNumerator u τ) q] at this
    nth_rewrite 3 [← one_mul (automorphyDenominator u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, mul_fromRows, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change actionNumerator _ _ * _ = actionNumerator _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end Siegel4.GroupAction2
