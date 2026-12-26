/- Reading edition
Uses a Bézout identity and interpolation over fiber roots to obtain polynomial
representatives after multiplying functions of polynomial growth by the cube of the
auxiliary polynomial.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.M.MultivariableLiouvillePolynomialGrowth
import P.Hyperbolicity.P.PolynomialEvaluationGrowthBounds
import P.Hyperbolicity.D.DividedDifferenceQuotientCoefficients

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

open baseData21.PairedPointwiseConditionStep.PolynomialGrowthLiouville baseData21.PairedPointwiseConditionStep.PolynomialEvalGrowth
  baseData21.PairedPointwiseConditionStep.DividedDifferenceCoeffs

variable {n : ℕ}

private def dividedDifferenceCoeff (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def specializePolynomial3 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : ComplexVec n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def weightedFiberRootSum (Z : PeriodRepresentation n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : ComplexVec n × ℂ → ℂ) (j : ℕ)
    (ξ : ComplexVec n) : ℂ :=
  ∑ r ∈ (specializePolynomial3 Z.eqn ξ).roots.toFinset, h (ξ, r) * evalAt4 b (ξ, r) * evalAt4 (dividedDifferenceCoeff Z.eqn j) (ξ, r)

private theorem eval_divided_difference_coeff (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : ComplexVec n) (r : ℂ) :
    evalAt4 (dividedDifferenceCoeff P j) (ξ, r) = divDiffCoeff (specializePolynomial3 P ξ) P.natDegree j r := by
  simp only [evalAt4, dividedDifferenceCoeff, divDiffCoeff, specializePolynomial3, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem nat_degree_specialize_eqn (Z : PeriodRepresentation n) (ξ : ComplexVec n) :
    (specializePolynomial3 Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem fiber_polynomial_ne_zero (Z : PeriodRepresentation n) (ξ : ComplexVec n) : specializePolynomial3 Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem point_mem_of_fiber_root (Z : PeriodRepresentation n) {ξ : ComplexVec n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0)
    (hr : r ∈ (specializePolynomial3 Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.periodPoints2 := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (fiber_polynomial_ne_zero Z ξ), Polynomial.IsRoot.def] at hr
  simpa [evalAt4, specializePolynomial3, Polynomial.eval_map] using hr

private theorem fiber_root_of_point_mem (Z : PeriodRepresentation n) {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) :
    p.2 ∈ (specializePolynomial3 Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (fiber_polynomial_ne_zero Z p.1), Polynomial.IsRoot.def]
  simpa [evalAt4, specializePolynomial3, Polynomial.eval_map] using hp.1

private theorem fiber_interpolation_identity (Z : PeriodRepresentation n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.additional_joint_input_proof) (h : ComplexVec n × ℂ → ℂ) (p : ComplexVec n × ℂ)
    (hp : p ∈ Z.periodPoints2) : ∑ j ∈ Finset.range Z.eqn.natDegree, weightedFiberRootSum Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.additional_joint_input_proof * h p := by
  have hRoot : (specializePolynomial3 Z.eqn p.1).IsRoot p.2 := by
    have := fiber_root_of_point_mem Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (fiber_polynomial_ne_zero Z p.1)] at this
  have hb : evalAt4 b p * (specializePolynomial3 Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.additional_joint_input_proof := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := hRoot
    rw [h0, mul_zero, zero_add] at this
    simpa [evalAt4, specializePolynomial3, Polynomial.eval_map] using this
  have key := sum_roots_divDiffCoeff_eq_at_root (nat_degree_specialize_eqn Z p.1).le (fiber_polynomial_ne_zero Z p.1)
    (fun r => h (p.1, r) * evalAt4 b (p.1, r)) hRoot
  simp only [weightedFiberRootSum, eval_divided_difference_coeff]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]


private theorem norm_sq_nonneg9 (ξ : ComplexVec n) : 0 ≤ normSq2 ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_sq_le_dim_mul_one_add_norm_sq (ξ : ComplexVec n) : normSq2 ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : normSq2 ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold normSq2
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc normSq2 ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem exists_root_bound_and_local_branch (hS : RootMonodromy) (Z : PeriodRepresentation n) : ∃ a₀ : ℕ, ∀ p ∈ Z.periodPoints2,
    ‖p.2‖ ≤ (2 + normSq2 p.1) ^ a₀ ∧ ∃ t, Z.IsLocalSection (ball p.1 (Z.scaledEvalPower a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, hNonempty⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := hNonempty.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem polynomial_growth_of_chart_eval (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : ComplexVec n) (r : ℂ), ‖r‖ ≤ (2 + normSq2 ξ) ^ a₀ → ‖evalAt4 M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := exists_polynomial_growth_bound_eval_two M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + normSq2 ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := norm_sq_le_dim_mul_one_add_norm_sq ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + normSq2 ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [norm_sq_nonneg9 ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖evalAt4 M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem fiber_coeff_polynomial_growth (hS : RootMonodromy) (Z : PeriodRepresentation n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : ComplexVec n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.periodPoints2, ‖h p‖ ≤ B * (1 + normSq2 p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0 → ‖weightedFiberRootSum Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := exists_root_bound_and_local_branch hS Z
  obtain ⟨growthConst, growthExp, hGrowthSpec, hGrowthBound⟩ := polynomial_growth_of_chart_eval b a₀
  obtain ⟨coeffConst, coeffExp, hCoeffSpec, hCoeffBound⟩ := polynomial_growth_of_chart_eval (dividedDifferenceCoeff Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * growthConst * coeffConst
  refine ⟨Z.eqn.natDegree * L, 2 * a + growthExp + coeffExp, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hRootBound : ∀ r ∈ (specializePolynomial3 Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * evalAt4 b (ξ, r) * evalAt4 (dividedDifferenceCoeff Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + growthExp + coeffExp) := by
    intro r hr
    have hp := point_mem_of_fiber_root Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + normSq2 ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + normSq2 ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := norm_sq_le_dim_mul_one_add_norm_sq ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + normSq2 ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + normSq2 ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [norm_sq_nonneg9 ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [norm_sq_nonneg9 ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖evalAt4 b (ξ, r)‖ * ‖evalAt4 (dividedDifferenceCoeff Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (growthConst * (1 + ‖ξ‖) ^ growthExp) * (coeffConst * (1 + ‖ξ‖) ^ coeffExp) := by
          gcongr
          · exact hGrowthBound ξ r hr₀
          · exact hCoeffBound ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + growthExp + coeffExp) := by simp only [L, pow_add]; ring
  have hcard : ((specializePolynomial3 Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (specializePolynomial3 Z.eqn ξ))
    rw [nat_degree_specialize_eqn] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖weightedFiberRootSum Z b h j ξ‖ ≤ ∑ r ∈ (specializePolynomial3 Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * evalAt4 b (ξ, r) * evalAt4 (dividedDifferenceCoeff Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (specializePolynomial3 Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + growthExp + coeffExp) := Finset.sum_le_sum hRootBound
    _ = (specializePolynomial3 Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + growthExp + coeffExp)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + growthExp + coeffExp)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + growthExp + coeffExp) := by ring

private theorem fiber_separable_of_eval_ne_zero (Z : PeriodRepresentation n) {ξ : ComplexVec n} (hξ : MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0) :
    (specializePolynomial3 Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.hBezout4
  have hEvalMap := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at hEvalMap
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof)⁻¹ * a.map (MvPolynomial.eval ξ) * specializePolynomial3 Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (specializePolynomial3 Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof)⁻¹ * (a.map (MvPolynomial.eval ξ) * specializePolynomial3 Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (specializePolynomial3 Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.additional_joint_input_proof) := by
      rw [specializePolynomial3, hEvalMap]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem differentiableAt_fiber_coeff (hS : RootMonodromy) (Z : PeriodRepresentation n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : ComplexVec n × ℂ → ℂ) (hh : Z.isHolomorphicOnBranches h) (j : ℕ) (point7 : ComplexVec n) (hξ : MvPolynomial.eval point7 Z.additional_joint_input_proof ≠ 0) :
    DifferentiableAt ℂ (weightedFiberRootSum Z b h j) point7 := by
  obtain ⟨a₀, ha₀⟩ := exists_root_bound_and_local_branch hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (specializePolynomial3 Z.eqn point7).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, hRhoDef⟩ : ∃ ρ, ρ = Z.scaledEvalPower a₀ point7 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval point7 Z.additional_joint_input_proof‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + normSq2 point7 := by linarith [norm_sq_nonneg9 point7]
    rw [hRhoDef, PeriodRepresentation.scaledEvalPower]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (fiber_separable_of_eval_ne_zero Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, nat_degree_specialize_eqn]
  have hex : ∀ r : R, ∃ t, Z.IsLocalSection (ball point7 ρ) t ∧ t point7 = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (point7, r.1) (point_mem_of_fiber_root Z hξ (hR ▸ r.2))).2
    exact ⟨t, hRhoDef ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) point7 := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have hRootsSeparated : ∀ᶠ ξ in 𝓝 point7, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases hNe45 : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd hNe45 h'
    · have : t r point7 ≠ t r' point7 := by
        rw [ht₀, ht₀]; exact fun e => hNe45 (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 point7, ξ ∈ ball point7 ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : weightedFiberRootSum Z b h j =ᶠ[𝓝 point7] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * evalAt4 b (ξ, t r ξ) * evalAt4 (dividedDifferenceCoeff Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [hRootsSeparated, hball] with ξ hDistinct9 hXiAux2
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra hNe45; exact hDistinct9 r r' hNe45 e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (specializePolynomial3 Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.periodPoints2 := (ht r).2.2 ξ hXiAux2
      show t r ξ ∈ (specializePolynomial3 Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (fiber_polynomial_ne_zero Z ξ), Polynomial.IsRoot.def]
      simpa [evalAt4, specializePolynomial3, Polynomial.eval_map] using hp.1
    have hRootsImage : Finset.univ.image (fun r : R => t r ξ) = (specializePolynomial3 Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_degree_specialize_eqn Z ξ).le)
    unfold weightedFiberRootSum
    rw [← hRootsImage, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) point7 := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hDiffAt : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) point7 :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (hDiffAt.mul (differentiableAt_eval2_comp b htd)).mul (differentiableAt_eval2_comp _ htd)

private theorem differentiable_sq_mul_of_growth (f : ComplexVec n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro point7
  have hu := differentiable_mv_polynomial_eval4 D
  by_cases h₀ : MvPolynomial.eval point7 D = 0
  · have hball : ∀ᶠ ξ in 𝓝 point7, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖point7‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds point7 one_pos] with ξ hξ
      by_cases hEvalZero64 : MvPolynomial.eval ξ D = 0
      · simp [hEvalZero64]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖point7‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ point7
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ hEvalZero64
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖point7‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have hDfBigO : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 point7] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 point7) (𝓝 0) := by
      simpa [h₀] using (hu point7).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 point7] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have hDBigO : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 point7] fun ξ => ‖ξ - point7‖ := by
      simpa [h₀] using (hu point7).hasFDerivAt.isBigO_sub.norm_right
    have hD2fLittleO : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 point7] fun ξ => ‖ξ - point7‖ * 1 :=
      (hDBigO.mul_isLittleO (hDfBigO.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : ComplexVec n →L[ℂ] ℂ) point7 := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : ComplexVec n => ‖ξ - point7‖ * 1) =O[𝓝 point7] fun ξ => ξ - point7 := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : ComplexVec n => ξ - point7) (𝓝 point7)).norm_left
      simpa using hD2fLittleO.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu point7).pow 2).mul (hd point7 h₀)

private theorem polynomial_growth_sq_mul (f : ComplexVec n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := exists_polynomial_growth_bound_eval D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem polynomial_extension_by_interpolation : PairedPointwiseConditionStep := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.hBezout4
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.additional_joint_input_proof ^ 2 * weightedFiberRootSum Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := fiber_coeff_polynomial_growth hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := polynomial_growth_sq_mul _ Z.additional_joint_input_proof K k hK
    exact exists_mvPolynomial_of_polynomial_growth _
      (differentiable_sq_mul_of_growth _ Z.additional_joint_input_proof (differentiableAt_fiber_coeff hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := fiber_interpolation_identity Z a b hab h p hp
    simp only [evalAt4, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ 2 * weightedFiberRootSum Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, weightedFiberRootSum Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end ArithmeticCore.Hyperbolic2
