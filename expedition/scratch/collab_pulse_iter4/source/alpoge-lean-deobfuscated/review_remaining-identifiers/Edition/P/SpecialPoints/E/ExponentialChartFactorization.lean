/- Reading edition
Establishes exponential and matrix norm estimates and factors homogeneous function norms
through a holomorphic function of exponentiated chart coordinates.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.R.RootOfUnityFilterLowerBounds
import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
open PureShimura2 PureShimura2.Datum2 Matrix Complex Metric K Function
open EntrywiseAnalyticAt.Y (isAutomorphism_e2_shift rational_action_mul)
open Siegel2 (ex)
variable {D : Datum2} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance levelPowerGrowthIterate {g : MonotoneWithAckermannLowerBound F} {B : ScaleAtLeast65536 R} : levelPowerOperator (scaleOfGrowthBound g B) (F^[j] R) j := ⟨le_rfl⟩
theorem le_iterate_of_scale_bound (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : levelPowerOperator (scaleOfGrowthBound g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  le_affineLineGrading_of_le (scaleOfGrowthBound g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem digitLinearCombo_le_exp : bracket2 b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem digitLinearCombo_le_scaled_half_exp (h : 1 ≤ b) : bracket2 b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem height_bound_nat_div_nat {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : flagWeightsSatisfy R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def chartExponential (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem norm_chartExponential_apply (z : Fin m → ℂ) (j : Fin m) : ‖chartExponential z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [chartExponential, ex, norm_exp]
  simp
  ring
theorem chartExponential_mem_closedBall {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : chartExponential z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (norm_chartExponential_apply z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem norm_imaginary_vector_le (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem le_exp_neg_norm_of_coordinate_bounds {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem matrix_point_norm_two_sided {a : D.NilpotentConeData} (n : natSmulCancels R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ≤ bracket2 b z ∧ 1 ≤ bracket2 b z * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem tensorPow_le {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem exists_cusp_expansion (idealUnit : N.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hResidueLift2 : EntrywiseAnalyticAt.SideFactorFamily) {a : D.NilpotentConeData} (n : natSmulCancels R b a) (b1 : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.IsAutomorphicForm 3 k f) {s : ℝ} (u : ∀ y ∈ boundedLocus D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (EntrywiseAnalyticAt.BoundedEquationFamily D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y → ‖f y‖ = ‖Θ (chartExponential z)‖ * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ k := by
  have tr := n.tr x hx
  have hInvLeOne : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 b1) b.cast_nonneg
  have hInvNonneg : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.hCompact2.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := hResidueLift2 D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨hFirstPart, hSecondPart, -⟩ := (cn D).1 _ (isAutomorphism_e2_shift idealUnit a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have hRhoPos : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hRhoPos.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) hRhoPos.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.idx5 (D.e2 (a.coordVal fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ IsProductDecomp.differentiableOn_div_const (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y → ‖f y‖ = ‖T (chartExponential z)‖ * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (idealUnit D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • chartExponential (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, chartExponential, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((rational_action_mul idealUnit X (isAutomorphism_e2_shift idealUnit a _) t' (isAutomorphism_e2_shift idealUnit a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, hSecondPart, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have hTransfer := IsProductDecomp.norm_eval_le_of_homogeneous hRhoPos d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, hzEq⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [hzEq]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [hzEq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg hInvNonneg, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have hzImage : chartExponential z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, chartExponential, ex, hzEq]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, hyFirst, -, hyLast⟩ := tr z im
    have p := growth_le_of_norm_le nz l
    refine (tensorPow_le (k := k) (hyLast.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← hzImage, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, hyFirst.trans p⟩) (by positivity)
  have hBallSub := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono hBallSub, fun q m => ⟨hTransfer q (hBallSub m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (hBallSub m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 hInvNonneg).trans (v j)⟩

end PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds
