/- Reading edition
Combines quantitative root separation and approximation estimates to construct a
differentiable nearby root selector and establish the base comparison for period
representations.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialEvaluationGrowthBounds
import P.Hyperbolicity.M.MonicFiberRootEstimates
import P.Hyperbolicity.A.AnalyticPolynomialFamiliesAndSimpleRoots
import P.Hyperbolicity.P.PseudoconvexAnalyticSublevelDomains
import P.Hyperbolicity.L.LocalComplexImplicitRoot

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2

open baseData21.BaseComparisonStep

variable {n : ℕ}

private theorem scaled_lt_pow_of_sq_lt {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (hDeltaLe25 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have hNPos : 0 < N := by linarith
  have hDeltaPowLe : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le hDeltaLe25 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hExpLe : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have hKMSqPos : 0 < (K * M ^ L) ^ 2 := by positivity
  have hDivPowEq : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← hDivPowEq]; exact mul_lt_mul_of_pos_right h hKMSqPos
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 hExpLe
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def rootSeparationRadius (K : ℝ) (L : ℕ) (Z : PeriodRepresentation n) (ξ : ComplexVec n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ / (K * (1 + ‖ξ‖) ^ L)

private def RootSeparationBound (K : ℝ) (L : ℕ) (Z : PeriodRepresentation n) : Prop :=
  ∀ (ξ : ComplexVec n) (t t' : ℂ), MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0 → evalAt4 Z.eqn (ξ, t) = 0 →
    evalAt4 Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def nearbyRoot (K : ℝ) (L : ℕ) (Z : PeriodRepresentation n) (q : ComplexVec (n + 1)) : ℂ :=
  if h : ∃ t, evalAt4 Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < rootSeparationRadius K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def normalizedEquationMap (κ : ℝ) (A : ℕ) (Z : PeriodRepresentation n) (q : ComplexVec (n + 1)) : ComplexVec (n + 1) := fun j =>
  (κ : ℂ) * evalAt4 Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ^ Z.eqn.natDegree

private theorem roots_eq_of_dist_lt_separation {K : ℝ} {L : ℕ} {Z : PeriodRepresentation n} (hK : 0 < K) (hsep : RootSeparationBound K L Z)
    {ξ : ComplexVec n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0) (ht : evalAt4 Z.eqn (ξ, t) = 0)
    (ht' : evalAt4 Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < rootSeparationRadius K L Z ξ) : t = t' := by
  by_contra hNonzero
  have h1 := hsep ξ t t' hΔ ht ht' hNonzero
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [rootSeparationRadius, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem selected_root_eq_of_half_separation {K : ℝ} {L : ℕ} {Z : PeriodRepresentation n} (hK : 0 < K) (hsep : RootSeparationBound K L Z)
    {q : ComplexVec (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ≠ 0)
    (ht : evalAt4 Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < rootSeparationRadius K L Z (Fin.tail q) / 2) :
    nearbyRoot K L Z q = t := by
  unfold nearbyRoot
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine roots_eq_of_dist_lt_separation hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem analyticAt_normalized_equation_map (κ : ℝ) (A : ℕ) (Z : PeriodRepresentation n) {q : ComplexVec (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ≠ 0) : AnalyticAt ℂ (normalizedEquationMap κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : ComplexVec (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : ComplexVec (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (AnalyticPolynomialFamiliesAndSimpleRoots.analyticAt_eval_tail_head Z.eqn q)).mul (hw.pow A)).div
    ((AnalyticPolynomialFamiliesAndSimpleRoots.analyticAt_eval_tail Z.additional_joint_input_proof q).pow _) (pow_ne_zero _ hq)

private theorem equation_bound_of_map_sq_norm_lt_one {κ : ℝ} {A : ℕ} {Z : PeriodRepresentation n} (hκ : 0 < κ) {q : ComplexVec (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ≠ 0) (hq : normSq2 (normalizedEquationMap κ A Z q) < 1) :
    κ * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with hwDef
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have hEntryBound26 : ‖normalizedEquationMap κ A Z q j‖ < 1 := by
    have hle : ‖normalizedEquationMap κ A Z q j‖ ^ 2 ≤ normSq2 (normalizedEquationMap κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖normalizedEquationMap κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (normalizedEquationMap κ A Z q j)]
  have hNormEq32 : ‖normalizedEquationMap κ A Z q j‖ = κ * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof‖ ^ Z.eqn.natDegree := by
    simp [normalizedEquationMap, w, norm_pow, abs_of_pos hκ]
  rw [hNormEq32, div_lt_one (by positivity)] at hEntryBound26
  calc κ * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left hEntryBound26 (by positivity)


private theorem exists_root_within_quarter_separation {K polyConst : ℝ} {L growthExp2 : ℕ} {Z : PeriodRepresentation n} (hK : 0 < K) (hConstNonneg8 : 0 ≤ polyConst)
    (hPolyGrowth : ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ≤ polyConst * (1 + ‖ξ‖) ^ growthExp2) {ξ : ComplexVec n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + polyConst ^ Z.eqn.natDegree) * ‖evalAt4 Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + growthExp2) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ^ Z.eqn.natDegree) :
    ∃ t, evalAt4 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < rootSeparationRadius K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with hMDef
  set δ := ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖
  set y := ‖evalAt4 Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have hMPos : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have hBaseConstPos : 0 < polyConst := by
    rcases hConstNonneg8.lt_or_eq with h | h
    · exact h
    · have := hPolyGrowth ξ; rw [← h, zero_mul] at this; linarith
  have hMSumLe : M ^ (growthExp2 * d) ≤ M ^ ((L + growthExp2) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have hMLLe : M ^ (L * d) ≤ M ^ ((L + growthExp2) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have hYLtOne : y < 1 := by
    have hDeltaPowBound : δ ^ d ≤ polyConst ^ d * M ^ ((L + growthExp2) * d) := by
      calc δ ^ d ≤ (polyConst * M ^ growthExp2) ^ d := pow_le_pow_left₀ hδ.le (hPolyGrowth ξ) d
        _ = polyConst ^ d * M ^ (growthExp2 * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : polyConst ^ d * M ^ ((L + growthExp2) * d) * y < polyConst ^ d * M ^ ((L + growthExp2) * d) * 1 := by
      have : polyConst ^ d * y * M ^ ((L + growthExp2) * d) ≤ ((4 * K) ^ d + polyConst ^ d) * y * M ^ ((L + growthExp2) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hSepQuarter : rootSeparationRadius K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [rootSeparationRadius, ← hMDef, div_div]; congr 1; ring
  have hYLtSepPow : y < (rootSeparationRadius K L Z ξ / 4) ^ d := by
    rw [hSepQuarter, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + polyConst ^ d) * y * M ^ ((L + growthExp2) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + growthExp2) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + growthExp2) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have hSepQuarterPos : 0 < rootSeparationRadius K L Z ξ / 4 := by rw [hSepQuarter]; positivity
  set ρ := min 1 (rootSeparationRadius K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos hSepQuarterPos
  have hYLtRhoPow : y < ρ ^ d := by
    rcases min_choice 1 (rootSeparationRadius K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact hYLtOne
    · rw [show ρ = rootSeparationRadius K L Z ξ / 4 from h]; exact hYLtSepPow
  obtain ⟨t, ht, hst⟩ := MonicFiberRootEstimates.exists_near_root_of_small_residual Z ξ s hρ hYLtRhoPow
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem differentiableAt_selected_root {K : ℝ} {L : ℕ} {Z : PeriodRepresentation n} (hK : 0 < K)
    (hsep : RootSeparationBound K L Z) {q : ComplexVec (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ≠ 0) (ht : evalAt4 Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < rootSeparationRadius K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (nearbyRoot K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := AnalyticPolynomialFamiliesAndSimpleRoots.exists_nonzero_deriv_at_root Z hΔ ht
  obtain ⟨φ, hφt, hPhiCont, hPhiRoot⟩ :=
    LocalComplexImplicitRoot.exists_local_implicit_root2 (AnalyticPolynomialFamiliesAndSimpleRoots.contDiffAt_eval_params_vars Z.eqn _) hc hc0 ht
  let T : ComplexVec (n + 1) →L[ℂ] ComplexVec n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := hPhiCont.comp q T.differentiableAt
  have hEventualRoot : ∀ᶠ q' in 𝓝 q, evalAt4 Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually hPhiRoot
  have hEvalCont : Continuous fun q' : ComplexVec (n + 1) => MvPolynomial.eval (T q') Z.additional_joint_input_proof :=
    (MvPolynomial.continuous_eval Z.additional_joint_input_proof).comp T.continuous
  have hEventualEvalNe : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.additional_joint_input_proof ≠ 0 :=
    hEvalCont.continuousAt.eventually_ne hΔ
  have hSepCont : Continuous fun q' : ComplexVec (n + 1) => rootSeparationRadius K L Z (T q') / 2 := by
    unfold rootSeparationRadius
    refine ((hEvalCont.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have hDistCont : ContinuousAt (fun q' : ComplexVec (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have hSepPos : 0 < rootSeparationRadius K L Z (Fin.tail q) := by
    unfold rootSeparationRadius; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have hEventualClose : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < rootSeparationRadius K L Z (T q') / 2 := by
    refine hDistCont.eventually_lt hSepCont.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < rootSeparationRadius K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : nearbyRoot K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [hEventualRoot, hEventualEvalNe, hEventualClose] with q' h1 h2 h3
    exact selected_root_eq_of_half_separation hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem base_comparison_of_root_estimates : BaseComparisonStep := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := MonicFiberRootEstimates.aux_eval_le_poly_mul_root_distance Z
  obtain ⟨K2, L2, hK2, hSepBound⟩ := MonicFiberRootEstimates.residual_le_poly_mul_root_distance Z
  obtain ⟨polyConst, growthExp2, hConstNonneg8, hPolyGrowth⟩ := baseData21.PairedPointwiseConditionStep.PolynomialEvalGrowth.exists_nonneg_growth_bound_eval Z.additional_joint_input_proof
  set d := Z.eqn.natDegree with hd
  set A := (L1 + growthExp2) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + polyConst ^ d) with hKappa4
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt polyConst (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨powExp, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hSepOfEval : ∀ q : ComplexVec (n + 1), MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ≠ 0 →
      normSq2 (normalizedEquationMap κ A Z q) < 1 → ((4 * K1) ^ d + polyConst ^ d) * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + growthExp2) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof‖ ^ d := by
    intro q h1 h2
    have h := equation_bound_of_map_sq_norm_lt_one hκ h1 h2
    have hTwoPowPos : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ hTwoPowPos.le
    calc 2 ^ A * (((4 * K1) ^ d + polyConst ^ d) * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖evalAt4 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [hKappa4]; ring
      _ < _ := h
  have hSepPos : ∀ ξ : ComplexVec n, MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0 → 0 < rootSeparationRadius K1 L1 Z ξ := fun ξ hΔ => by
    unfold rootSeparationRadius; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof ≠ 0 ∧ normSq2 (normalizedEquationMap κ A Z q) < 1}, nearbyRoot K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + growthExp2) + c1 + powExp + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : ComplexVec (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact PseudoconvexAnalyticSublevelDomains.pseudoconvex_ne_zero_sq_norm_lt_one (g := fun q => MvPolynomial.eval (Fin.tail q) Z.additional_joint_input_proof)
      hL ((MvPolynomial.continuous_eval Z.additional_joint_input_proof).comp hT)
      (fun q _ => AnalyticPolynomialFamiliesAndSimpleRoots.analyticAt_eval_tail Z.additional_joint_input_proof q) (fun q hq => analyticAt_normalized_equation_map κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := exists_root_within_quarter_separation hK1 hConstNonneg8 hPolyGrowth hq.1 (hSepOfEval q hq.1 hq.2)
    exact (differentiableAt_selected_root hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := exists_root_within_quarter_separation hK1 hConstNonneg8 hPolyGrowth hq.1 (hSepOfEval q hq.1 hq.2)
    have hσ := hSepPos _ hq.1
    rw [selected_root_eq_of_half_separation hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [PeriodRepresentation.scaledEvalPower] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with hMDef
    set δ := ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ with hDeltaDef
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have hNormSqNonneg : 0 ≤ normSq2 ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + normSq2 ξ := by linarith
    have hMN : M ≤ 2 + normSq2 ξ := by
      have hξ : ‖ξ‖ ≤ 1 + normSq2 ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ normSq2 ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have hDeltaLe25 : δ ≤ (2 + normSq2 ξ) ^ (c0 + growthExp2) := by
      calc δ ≤ polyConst * M ^ growthExp2 := hPolyGrowth ξ
        _ ≤ 2 ^ c0 * (2 + normSq2 ξ) ^ growthExp2 := by gcongr
        _ ≤ (2 + normSq2 ξ) ^ c0 * (2 + normSq2 ξ) ^ growthExp2 := by gcongr
        _ = (2 + normSq2 ξ) ^ (c0 + growthExp2) := (pow_add _ _ _).symm
    have hi := scaled_lt_pow_of_sq_lt (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      hDeltaLe25 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := scaled_lt_pow_of_sq_lt (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      hDeltaLe25 hM1 hMN one_pos (by norm_num) (by omega) hs
    have hSepLemma := scaled_lt_pow_of_sq_lt (k := d) (L := L2 + A) (c := powExp) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN hDeltaLe25 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have hDistLtSepHalf : ‖s - t‖ < rootSeparationRadius K1 L1 Z ξ / 2 := by
      have : rootSeparationRadius K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [rootSeparationRadius, ← hMDef, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖evalAt4 Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := hSepBound ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : ComplexVec (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with hLiftEq
    have hXNonneg : 0 ≤ X := by positivity
    have hScaledXLtOne : (n + 1 : ℝ) * X < 1 := by
      rw [hLiftEq, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := hSepLemma
    have hX1 : X ≤ 1 := by nlinarith
    have hEntryBound26 : ∀ j, ‖normalizedEquationMap κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have hNormEq32 : ‖normalizedEquationMap κ A Z (Fin.cons s ξ) j‖ = κ * ‖evalAt4 Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : ComplexVec (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [normalizedEquationMap, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [hNormEq32, hLiftEq]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, selected_root_eq_of_half_separation hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using hDistLtSepHalf)⟩
    calc normSq2 (normalizedEquationMap κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hEntryBound26 j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := hScaledXLtOne

end ArithmeticCore.Hyperbolic2
