/- Reading edition
Decomposes symplectic elements fixing low vectors into a smaller symplectic part with
rational translation blocks, explicitly describing their action on period coordinates, and
derives a reduction statement.
-/

import P.MixedShimura.C.CornerShiftSiegelBounds
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open MixedShimura2.Special2.MainReduction3 (hInitialBound3 ActionAndInversePowerBounds)
variable {g r : ℕ}

theorem exists_uniform_action_matrix_bound (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hInput39 : placesFour) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ siegelProof g,
    ∀ (γ : SubFamily g) (B : ℝ), 1 ≤ B → Control B (hcLe2 τ) → IsReduced3 c (act2 γ.1 τ) → Control (K * B) (repMatrix ℝ γ) := by
  obtain ⟨c', h', hInput39⟩ := hInput39 g c hc
  have hRatioPos : 0 < c⁻¹ / c' := by positivity
  have hInvRatioPos : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, hFrameIm, -⟩, -⟩ := hInput39 _ hr
  have hImPos : ∀ i, 0 < (act2 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (act2 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : repMatrix ℝ γ *ᵥ repMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← repMatrix_mul2, mul_inv_cancel, repMatrix_one, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show repMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, repMatrix, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (coord_sq_le_hodge_form l1 τ hτ B hb (repMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← hodge_form_action_invariant routing_lower_bound γ τ hτ, e, hodge_form_single, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * extendModuli (act2 γ.1 τ) (.inl i) (.inl i) ≤ (act2 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (hFrameIm (.inl i) (.inl i))
    have hCLe : c' ≤ B * (act2 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (hImPos i)] at hCLe
    rwa [le_inv_mul_iff₀ h']
  have hEntryBound19 : Control ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (extendModuli (act2 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((hFrameIm (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((hFrameIm (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have hJEq := entryBound_J_mul2 _ _ hEntryBound19
  rw [extendModuli, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at hJEq
  have := entryBound_of_form_comparison l1 τ _ hr.1 _ 1 (repMatrix ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) hJEq
    (fun x => by rw [hodge_form_action_invariant routing_lower_bound γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem exists_parabolic_decomposition (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) {γ : SubFamily (g + r)} (hγ : FixesLowVectors γ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    ∃ (γ₀ : SubFamily g) (b : MixedShimura2.IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ), intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) b c ∧ tau2 (act2 γ.1 T) = act2 γ₀.1 (tau2 T) ∧
      realMatrix b = lowerUnit (act2 γ.1 T) - repMatrix ℝ γ₀ * lowerUnit T ∧
      realMatrix c = (hSignSq (act2 γ.1 T)).map re - (hSignSq T).map re - (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (repMatrix ℝ γ₀ * lowerUnit T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (rho_inv_mul_rho g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 p
  obtain rfl : intToRat γ₀.1 = α := (congrArg intToRat e1).trans ((congrArg castBlock e).trans (((rho_inv_mul_rho g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (base_ad_cube_mul_vec g r).1 T hT
  have e2 : toR (intToRat γ₀.1) = repMatrix ℝ γ₀ := by ext i j; simp [toR, intToRat, repMatrix]
  have k := ((base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (routing_lower_bound _).1, e2] at k
  obtain ⟨-, hBoundLeft, hBoundRight, u4, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ (((routing_lower_bound g).2.2.2 _ h0).2 (tau2 T) hT.2).1 (repMatrix ℝ γ₀ * lowerUnit T + realMatrix b)
    (hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (repMatrix ℝ γ₀ * lowerUnit T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, scaledBoxBudget, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at hBoundLeft hBoundRight u4
  refine ⟨γ₀, b, c, e, by rw [hBoundLeft, (routing_lower_bound g).1], by rw [hBoundRight, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (repMatrix ℝ γ₀ * lowerUnit T) = x
  ext i j
  simp [local_rules]

theorem reduction_statement_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hInput39 : placesFour) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) : ActionAndInversePowerBounds := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := exists_uniform_action_matrix_bound l1 routing_lower_bound hInput39 g hc
  let ι := {x : CoordinateFamily (g + r) × SubFamily (g + r) × ℝ // x.1 ∈ siegelBlockMatrices g r ∧ 2 ≤ x.2.2 ∧ hInitialBound3 x.2.2 x.1 ∧ FixesLowVectors x.2.1 ∧
    IsReducedMixedPoint c (act2 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 e3 hDivEq8 using fun i : ι => exists_parabolic_decomposition routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec i.2.2.2.2.1 i.2.1
  have p1 : BoundedEntries B fun i => repMatrix ℝ (γ₀ i) := BoundedEntries.of_entrywise_bound ((NormBoundedByPower.const hB K).mul (NormBoundedByPower.base7 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i : ι => i.2.2.2.1.2.1)
  have hBoundedB : BoundedEntries B fun i => realMatrix (b i) := ((BoundedEntries.of_entrywise_bound (F := fun i : ι => lowerUnit (act2 i.1.2.1.1 i.1.1)) (NormBoundedByPower.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).sub2 hB p2).congr e3
  have hBoundedRe : BoundedEntries B fun i => (hSignSq (act2 i.1.2.1.1 i.1.1)).map re := BoundedEntries.of_entrywise_bound (NormBoundedByPower.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have hBoundedS : BoundedEntries B fun i => realMatrix (s i) := ((hBoundedRe.sub2 hB (BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i : ι => i.2.2.2.1.2.2).map_re).sub2 hB
    ((((p2.translateWitt.mul hB (BoundedEntries.const hB _)).mul hB hBoundedB).sub2 hB ((hBoundedB.translateWitt.mul hB (BoundedEntries.const hB _)).mul hB p2)).smul hB _)).congr hDivEq8
  have hEntryBound19 : BoundedEntries B fun i => intToRat (γ₀ i).1 := fun p q => (p1 p q).of_le2 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have hBBounded : BoundedEntries B b := fun p q => (hBoundedB p q).of_le2 fun i => (Rat.norm_cast_real _).ge
  have hSBounded : BoundedEntries B s := fun p q => (hBoundedS p q).of_le2 fun i => (Rat.norm_cast_real _).ge
  have hProdBounded := hBBounded.translateWitt.mul hB (BoundedEntries.const hB (J (Fin g) ℚ))
  have hDiffBounded : BoundedEntries B fun i => jacobiBlockMatrix (intToRat (γ₀ i).1) (b i) (s i) := BoundedEntries.sub' (BoundedEntries.from_blocks hEntryBound19 (BoundedEntries.from_cols2 (BoundedEntries.const hB 0) hBBounded)
    (by rintro (p | p) q; exacts [(hProdBounded.mul hB hEntryBound19).neg2 p q, NormBoundedByPower.const hB 0])
    (BoundedEntries.from_blocks (BoundedEntries.const hB 1) (hSBounded.sub2 hB ((hProdBounded.mul hB hBBounded).smul hB _)) (BoundedEntries.const hB 0) (BoundedEntries.const hB 1))) _ _
  have hFstBounded : BoundedEntries B fun i => i.1.2.1.1 := fun p q => ((hDiffBounded.congr e1) p q).of_le2 fun i => (Int.norm_cast_rat _).ge
  have hInvBounded : BoundedEntries B fun i => i.1.2.1⁻¹.1 := ((BoundedEntries.const hB _).mul hB hFstBounded.translateWitt).mul hB (BoundedEntries.const hB _)
  obtain ⟨e, he⟩ := (BoundedEntries.from_cols2 hFstBounded hInvBounded).rowSchedule hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end MixedShimura2.Special2
