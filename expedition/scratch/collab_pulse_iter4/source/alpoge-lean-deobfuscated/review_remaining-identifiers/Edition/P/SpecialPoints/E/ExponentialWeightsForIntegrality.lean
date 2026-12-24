/- Reading edition
Controls inverse exponential products and approximation errors using imaginary parts, then
combines these bounds with basis degree estimates to obtain a bounded polynomial for
integrality.
-/

import P.SpecialPoints.U.UnipotentExponentialBounds

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.FrameGraph
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def sumImAddOne (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def inverseExponentialWeight (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem inverse_exponential_weight_pos : 0 < inverseExponentialWeight R z := Real.exp_pos _
theorem shifted_im_sum_nonneg (c : z ∈ U a) : 0 ≤ sumImAddOne z := sum_nonneg fun j _ => by linarith [c j]
theorem exp_product_le_scaled_weight (b : ScaleAtLeast65536 R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * sumImAddOne z) * Real.exp (2 * sumImAddOne z) * Real.exp (2 * sumImAddOne z) ≤ X * inverseExponentialWeight R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = sumImAddOne z - a := by simp [sumImAddOne, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y inverse_exponential_weight_pos.le)
  rw [inverseExponentialWeight, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := shifted_im_sum_nonneg c
  have p2 : 3 * (R * sumImAddOne z) ≤ π * (R * sumImAddOne z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem norm_inverse_prod_eq_weight : ‖∏ j, (hIdem4 z j)⁻¹ ^ R‖ = inverseExponentialWeight R z := by
  simp only [norm_prod, norm_pow, hIdem4, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, inverseExponentialWeight, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem exp_prod_mul_inverse_prod : (∏ j, hIdem4 z j ^ R) * ∏ j, (hIdem4 z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, hIdem4, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem exp_two_pi_I_add_single_one (j : Fin a) : hIdem4 (z + Pi.single j 1) = hIdem4 z := funext fun l => by
  rw [hIdem4, hIdem4, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem exists_quadratic_coord_slice {n : ℕ} {Θ : V a → weights5 n} {N : Fin a → weights5 n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = quadraticBinomial (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ certificateBoxes (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = quadraticBinomial (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← update_add_eq_update_add_single, zero_add]
  simp only [certificateBoxes, this, quadraticBinomial, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem weight_two_mul_empty : wt (2 * R) ∅ z = inverseExponentialWeight R z * inverseExponentialWeight R z := by rw [inverseExponentialWeight, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem inverse_prod_approximation_bound {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, hIdem4 z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (hIdem4 z j)⁻¹ ^ R - u‖ ≤ δ * inverseExponentialWeight R z := by
  rw [← norm_inverse_prod_eq_weight, ← one_mul u, ← exp_prod_mul_inverse_prod (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (hPowLeTwoPow : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have hTwoLeX : (2 : ℝ) ≤ X := by exact_mod_cast x
  have hOneLeN11 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have hPowerProdLe : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast hPowLeTwoPow
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 hPowerProdLe

theorem pow_bound_le_counting_bound (one : PolynomialReproductionWithDecay) (auxiliary_bound_of_function_estimate : LocalIntegrality2) : BoundedPolynomialForIntegrality := by
  intro R a n q m f G G' T b M hFirstInput hSecondInput co
  obtain ⟨p, dp, hPolyCondition, hPolyEstimate⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, hXEstimate, hLEstimate, hPowLeTwoPow, hFinalEstimate⟩ := exists_auxiliary_degree_bounds b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have hRLeX : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, hThetaBound⟩ := exists_bounded_nilpotent_product b hn (N := fun j => T j - 1) (fun j => ⟨(M.wittVariables j).1, fun l =>
    (((M.wittVariables j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.wittVariables j).2.2 i k, entrywise_bound_one i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 hThetaBound
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, quadraticBinomial]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → EntrywiseNormBound (X * Real.exp (2 * sumImAddOne z)) (Θ w) := fun z c y w e =>
    (hThetaBound w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hXEstimate) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * sumImAddOne z) := fun z c => Real.one_le_exp (by linarith [shifted_im_sum_nonneg c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.remaining_condition z c).2 j).2]
  have hRealPartLeFive : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have hThetaProductBound : ∀ z ∈ U a, EntrywiseNormBound (X ^ 4 * inverseExponentialWeight R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := reduce2 (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show inverseExponentialWeight R z = inverseExponentialWeight R w by simp only [inverseExponentialWeight, e]]
    refine (EntrywiseNormBound.mul (c := R * Real.exp (R * sumImAddOne w)) (fun k i => (M.inducedMap w u y i k).2) (tb w u (hRealPartLeFive y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * sumImAddOne w) * Real.exp (2 * sumImAddOne w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * sumImAddOne w) * Real.exp (2 * sumImAddOne w) * Real.exp (2 * sumImAddOne w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * inverseExponentialWeight R w) := mul_le_mul_of_nonneg_left (exp_product_le_scaled_weight b ha hLEstimate u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → EntrywiseNormBound (X ^ 6 * inverseExponentialWeight R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := reduce2 (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.remaining_condition z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : sumImAddOne w = sumImAddOne z := by simp only [sumImAddOne, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (hRealPartLeFive y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * sumImAddOne w)) (fun i k => (M.inducedMap w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * sumImAddOne z) * Real.exp (2 * sumImAddOne z) * Real.exp (2 * sumImAddOne z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * inverseExponentialWeight R z) := mul_le_mul (by gcongr) (exp_product_le_scaled_weight b ha hLEstimate c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, hIdem4 z j ^ R) z := (Place2.abelianProd univ fun j _ => (co j).2.1.pow R).hAnalytic2 isOpen_shiftedUpperHalfPlanes hFirstInput.1
  choose P hCofWeight hParam3 using fun (t : Fin q) (k : Fin n) => auxiliary_bound_of_function_estimate a L (fun z => (∏ j, hIdem4 z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (analytic_at_matrix_mul_entry (fun k i => (M.hAnalytic2 i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (inverse_exponential_weight_pos (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← norm_inverse_prod_eq_weight]
      rw [← norm_mul, exp_prod_mul_inverse_prod, norm_one, one_mul]; exact hThetaProductBound z c t k, fun j => by simp only [exp_two_pi_I_add_single_one, mp z c]⟩
  obtain ⟨B, hB, hBColumns⟩ : ∃ B : V a → scaleFactor7 q n, (∀ z t k, B z t k = MvPolynomial.eval (hIdem4 z) (P t k) * ∏ j, (hIdem4 z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (hIdem4 z) (P t k) * ∏ j, (hIdem4 z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [exp_two_pi_I_add_single_one]⟩
  have pB : ∀ t k, Place2 (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((Place2.mv_polynomial_eval (hCofWeight t k) fun j => (co j).2.1).mul ((Place2.abelianProd univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.hAnalytic2 i k).1
  have hProductColumns : ∀ k, HasBoundedColumnExpansion f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [hBColumns, hp, ((M.remaining_condition z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, WeightedAnalyticError (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((hProductColumns k).hAnalytic2 ga hFirstInput i z c).sub (h4 z i k), fun j _ z c ξ x => (iterated_fwdDiff_of_quasiperiodic (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.wittVariables j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := mem_domain_of_mem_box c
    have y := inverse_exponential_weight_pos (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * inverseExponentialWeight R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact inverse_prod_approximation_bound (hParam3 t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.remaining_condition z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right hRLeX (by positivity)).trans_eq ?_)
    rw [weight_two_mul_empty]; ring
  choose v hRenameShifted hEntryAnalytic using fun k => exists_approximation_zeroed_coords ga hFirstInput hSecondInput (κ := slotDegree 3 (3 + 2 * R + 9)) (fun g B hAuxCondition y2 hOneLeN11 => hPolyEstimate g B hAuxCondition y2 fun z x y => hOneLeN11 z x (y.trans (by norm_num)))
    dp hPolyCondition (fun j => (co j).1) (hProductColumns k) (exists_quadratic_coord_slice h1 h2 k) (i0 k) univ
  choose A hEntryAnalyticOn eA using hRenameShifted
  rw [card_univ, Fintype.card_fin] at hEntryAnalyticOn hEntryAnalytic
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (hEntryAnalyticOn k t).mono hFinalEstimate, fun z c i k => ?_⟩
  obtain ⟨hErrorCondition, hErrorBound⟩ := ((hEntryAnalytic k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : weights5 n) i k - (1 : weights5 n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 hPowLeTwoPow
  refine ⟨hErrorCondition.trans w, fun j => le_trans (le_of_eq ?_) ((hErrorBound j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [coordDeriv2, fderiv_sub_const]

end PureShimuraBounds2.HeightSizeComparisons.FrameGraph
