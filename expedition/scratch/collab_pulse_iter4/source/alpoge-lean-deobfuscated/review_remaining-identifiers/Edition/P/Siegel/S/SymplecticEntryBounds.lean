/- Reading edition
Proves the integer representation matrix is multiplicative and symplectic and derives
entrywise bounds for period matrices and operators from bounds on the Hodge quadratic
form.
-/

import P.Siegel.H.HodgeFormHarnackComparison
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem repMatrix_mul2 (γ δ : SubFamily g) : repMatrix ℝ (γ * δ) = repMatrix ℝ γ * repMatrix ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem repMatrix_one : repMatrix ℝ (1 : SubFamily g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem repMatrix_symplectic (γ : SubFamily g) : (repMatrix ℝ γ)ᵀ * J (Fin g) ℝ * repMatrix ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : MatrixFamily g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have hJMapCast : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold repMatrix
  rw [← hJMapCast, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem hodge_form_action_invariant (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) (x : SymplecticIndex g → ℝ) :
    quadraticForm3 (act2 γ.1 τ) (repMatrix ℝ γ *ᵥ x) = quadraticForm3 τ x := by
  have e0 : toR (intToRat γ.1) = repMatrix ℝ γ := by ext i j; simp [toR, intToRat, repMatrix]
  have e1 : repMatrix ℝ γ⁻¹ * repMatrix ℝ γ = 1 := by rw [← repMatrix_mul2, inv_mul_cancel, repMatrix_one]
  have e := (((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 γ).1).2 τ hτ).2.1
  rw [← (routing_lower_bound g).1, e0, inv_eq_left_inv e1] at e
  have e3 : (repMatrix ℝ γ)ᵀ * (extendModuli (act2 γ.1 τ) * repMatrix ℝ γ) = extendModuli τ := by
    unfold extendModuli
    rw [e]
    calc _ = -((repMatrix ℝ γ)ᵀ * J (Fin g) ℝ * repMatrix ℝ γ * hcLe2 τ * (repMatrix ℝ γ⁻¹ * repMatrix ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, repMatrix_symplectic, Matrix.mul_one]
  unfold quadraticForm3
  rw [← e3, mulVec_mulVec, ← mulVec_mulVec x (repMatrix ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem posDef_entry_bound_of_diag {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : Control B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem entryBound_J_mul2 (B : ℝ) (A : MatrixFamily g ℝ) (h : Control B A) : Control B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem entryBound_mul_J2 (B : ℝ) (A : MatrixFamily g ℝ) (h : Control B A) : Control B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem hodge_form_single (τ : CoordinateFamily g) (i : SymplecticIndex g) : quadraticForm3 τ (Pi.single i 1) = extendModuli τ i i := by simp [quadraticForm3]

theorem hodge_form_single_le (τ : CoordinateFamily g) (B : ℝ) (h : Control B (hcLe2 τ)) (i : SymplecticIndex g) : quadraticForm3 τ (Pi.single i 1) ≤ B := by
  rw [hodge_form_single]
  exact (neg_le_abs _).trans (entryBound_J_mul2 B _ h i i)

theorem coord_sq_le_hodge_form (l1 : coefficientNorm2) (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) (B : ℝ) (h : Control B (hcLe2 τ)) (y : SymplecticIndex g → ℝ) (i : SymplecticIndex g) :
    0 < B ∧ y i ^ 2 ≤ B * quadraticForm3 τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [hodge_form_single]; exact hP.diag_pos) (hodge_form_single_le τ B h i)
  have e : extendModuli τ * -(hcLe2 τ * J (Fin g) ℝ) = 1 := by
    unfold extendModuli
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (hcLe2 τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : extendModuli τ *ᵥ (-(hcLe2 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(hcLe2 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (entryBound_mul_J2 B _ h i i)
  generalize -(hcLe2 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (extendModuli τ)ᵀ = extendModuli τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ extendModuli τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have e3 := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at e3
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold quadraticForm3
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem entryBound_of_form_comparison (l1 : coefficientNorm2) (τ τ' : CoordinateFamily g) (hτ' : τ' ∈ siegelProof g) (B μ : ℝ) (A : MatrixFamily g ℝ) (hμ : 0 ≤ μ) (h : Control B (hcLe2 τ))
    (h' : Control B (hcLe2 τ')) (hA : ∀ x, quadraticForm3 τ' (A *ᵥ x) ≤ μ ^ 2 * quadraticForm3 τ x) (C : ℝ) (hC : 1 ≤ C) : Control (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := coord_sq_le_hodge_form l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (hodge_form_single_le τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem entryBound_period (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) (B : ℝ) (hB : 1 ≤ B) (h : Control B (hcLe2 τ)) : Control ((g + 1) * B ^ 2) τ := by
  have hY : Control B (τ.map im) := by
    refine posDef_entry_bound_of_diag _ hτ.2 B fun i => le_trans ?_ (hodge_form_single_le τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : SymplecticIndex g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, hodge_form_eq_sum_squares τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem gram_bound_holds : SiegelEstimatesReduction := by
  intro l1 routing_lower_bound g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ siegelProof g, ∀ x, 0 ≤ quadraticForm3 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : SubFamily g) (x : SymplecticIndex g → ℝ), repMatrix ℝ γ *ᵥ (repMatrix ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← repMatrix_mul2, mul_inv_cancel, repMatrix_one, one_mulVec]
  have hBoundOfRealCast : ∀ (γ : SubFamily g) (B : ℝ), Control B (repMatrix ℝ γ) → Control B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => hodge_form_action_invariant routing_lower_bound γ τ hτ x, entryBound_period τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => entryBound_of_form_comparison l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hTauRel x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨hBoundOfRealCast _ _ ?_, hBoundOfRealCast _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hTauRel x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hTauRel x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change quadraticForm3 _ _ ≤ κ * quadraticForm3 _ _ ∧ quadraticForm3 _ _ ≤ κ * quadraticForm3 _ _
    rw [← hx γ x, hodge_form_action_invariant routing_lower_bound γ τ hτ, hodge_form_action_invariant routing_lower_bound γ τ' hτ']
    exact hE _
  · have e : hcLe2 τ' = J (Fin g) ℝ * extendModuli τ' := by
      unfold extendModuli
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine entryBound_J_mul2 _ _ (posDef_entry_bound_of_diag _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← hodge_form_single]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (hodge_form_single_le τ B h i) (by linarith))
  · refine entryBound_of_form_comparison l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : quadraticForm3 τ _ ≤ κ * quadraticForm3 τ' _ := (hE (repMatrix ℝ γ *ᵥ x)).2
    rw [e, hodge_form_action_invariant routing_lower_bound γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine entryBound_of_form_comparison l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← hodge_form_action_invariant routing_lower_bound γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end Siegel2.uniformHeightOrSubspace
