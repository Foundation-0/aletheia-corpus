/- Reading edition
Combines polynomial growth and local Lipschitz bounds to construct unique nearby fiber
branches with explicit radius estimates and controlled variation of rational coordinates.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.H.HolomorphicImplicitFunction
import P.Hyperbolicity.P.PolynomialGrowthLipschitzFunctions
import P.Hyperbolicity.E.EventualExponentChoice

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2
open PolyGrowthLipschitz

variable {n : ℕ}

private theorem norm_sq_nonneg9 (ξ : ComplexVec n) : 0 ≤ normSq2 ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem one_add_norm_le_two_add_sq_norm (ξ : ComplexVec n) : 1 + ‖ξ‖ ≤ 2 + normSq2 ξ := by
  have h0 := norm_sq_nonneg9 ξ
  have h : ‖ξ‖ ≤ 1 + normSq2 ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ normSq2 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem two_le_two_add_sq_norm (ξ : ComplexVec n) : 2 ≤ 2 + normSq2 ξ := by
  linarith [norm_sq_nonneg9 ξ]

private theorem mul_pow_le_mul_pow {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (hCLe26 : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul hCLe26 ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans hCLe26)

private theorem eval_params_vars_const (c : MvPolynomial (Fin n) ℂ) (q : ComplexVec n × ℂ) :
    evalAt4 (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem norm_pair_sub_eq_max (x y : ComplexVec n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem uniform_eval_and_lipschitz_bounds {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (lipConst : ℝ) (lipExp : ℕ), 1 ≤ lipConst ∧ ∀ i (p₀ q q' : ComplexVec n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖evalAt4 (Q i) p₀‖ ≤ lipConst * (1 + ‖p₀‖) ^ lipExp ∧
      ‖evalAt4 (Q i) q - evalAt4 (Q i) q'‖ ≤ lipConst * (1 + ‖p₀‖) ^ lipExp * ‖q - q'‖ := by
  choose C D hC hLipBound using fun i => polyLipschitz_eval2 (Q i)
  choose C' D' hC' hloc using fun i => (polyLipschitz_eval2 (Q i)).exists_polynomial_lipschitz_bound_unit_ball
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have hCLeSum : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have hDLeSum : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((hLipBound i p₀ p₀).1).trans
      (mul_pow_le_mul_pow (hC i) hCLeSum (by linarith [norm_nonneg p₀]) le_rfl hDLeSum)
  · have hCLeSum : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have hDLeSum : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (mul_pow_le_mul_pow (hC' i) hCLeSum (by linarith [norm_nonneg p₀]) le_rfl hDLeSum) (norm_nonneg _))

private theorem exists_polynomial_bound_on_period_points (Z : PeriodRepresentation n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.periodPoints2,
    ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ≤ C * (2 + normSq2 p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + normSq2 p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := polyLipschitz_mvPolynomial_eval Z.additional_joint_input_proof
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := exists_root_bound_of_monic Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (mul_pow_le_mul_pow hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (one_add_norm_le_two_add_sq_norm p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (mul_pow_le_mul_pow hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (one_add_norm_le_two_add_sq_norm p.1) (by omega))

private theorem norm_div_sub_div_le (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem quotient_error_le_half {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (hEpsLeOne5 : ε ≤ 1) (hδ : δ = ε * M) (hHalfDeltaLe : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (hRadiusSmall : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have hPLe : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have hEpsLeMul : ε ≤ ε * M := by nlinarith
  have hHalfEpsLe : ε / 2 ≤ δ' := by rw [hδ] at hHalfDeltaLe; linarith
  have hEpsLeDelta : ε ≤ δ := by rw [hδ]; exact hEpsLeMul
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have hPowLe : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le hEpsLeOne5 (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le hEpsLeOne5 (by omega)
  have haEpsBound : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) hEpsLeOne5
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le hHalfEpsLe e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right haEpsBound (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this hPowLe hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le hEpsLeDelta e) (pow_le_pow_left₀ hq.le hHalfEpsLe e) (by positivity)
        (pow_nonneg (hε.le.trans hEpsLeDelta) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem period_points_nonempty (Z : PeriodRepresentation n) : Z.periodPoints2.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ComplexVec n, MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.hDisc7 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have hDegNeZero : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hDegNeZero
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [evalAt4, Polynomial.eval_map] using hs


private theorem local_branch_of_quantitative_bounds (Z : PeriodRepresentation n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {basePoint25 : ComplexVec n} {s₀ : ℂ} (hp : (basePoint25, s₀) ∈ Z.periodPoints2) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (hEpsLeOne5 : ε ≤ 1) (hDeltaEq17 : ‖MvPolynomial.eval basePoint25 Z.additional_joint_input_proof‖ = ε * M)
    (hEpsLeLam : ε ≤ ‖evalAt4 Z.eqn.derivative (basePoint25, s₀)‖)
    (hRadiusSmall : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (hEvalLip : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖evalAt4 Z.eqn q - evalAt4 Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (hEqnLip : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖evalAt4 Z.eqn.derivative q - evalAt4 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (hDerivLip : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.additional_joint_input_proof - MvPolynomial.eval q'.1 Z.additional_joint_input_proof‖ ≤ M * ‖q - q'‖)
    (hLipA : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.additional_joint_input_proof ^ e - MvPolynomial.eval q'.1 Z.additional_joint_input_proof ^ e‖ ≤ M * ‖q - q'‖)
    (hSLip : ∀ i, ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖evalAt4 (S i) q - evalAt4 (S i) q'‖ ≤ M * ‖q - q'‖)
    (hSBound12 : ∀ i, ‖evalAt4 (S i) (basePoint25, s₀)‖ ≤ M) :
    ∃ t : ComplexVec n → ℂ, ∃ ρ > 0, (Z.IsLocalSection (ball basePoint25 r) t ∧ t basePoint25 = s₀ ∧
        ∀ ξ ∈ ball basePoint25 r, ‖MvPolynomial.eval basePoint25 Z.additional_joint_input_proof‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ∧
          ‖Z.normalizedPolynomialEval S e (ξ, t ξ) - Z.normalizedPolynomialEval S e (basePoint25, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball basePoint25 r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → evalAt4 Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : evalAt4 Z.eqn (basePoint25, s₀) = 0 := hp.1
  have hMPos15 : 0 < M := by linarith
  have hBaseDist : ‖(basePoint25, s₀) - (basePoint25, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval basePoint25 Z.additional_joint_input_proof‖ with hDelta2
  have hDeltaPos17 : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := evalAt4 Z.eqn.derivative (basePoint25, s₀) with hLamDef2
  have hLamNe3 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at hEpsLeLam; linarith
  have hMrBound : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have hSixteenLe2 : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hEpsLeOne5 (by omega)
    nlinarith [mul_le_mul_of_nonneg_right hSixteenLe2 (mul_pos (pow_pos hMPos15 2) hr).le]
  have hEpsSqLe : ε ^ 2 ≤ ε := by nlinarith
  have hMrLe : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos hMPos15 hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos hMPos15 2) hr).le
    nlinarith
  have hMrEps : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with hRhoDef2
  have hRhoPos : 0 < ρ := div_pos hε0 (by linarith)
  have hrLeRho : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hRhoLeOne : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hMRhoLe : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [hRhoDef2]; field_simp
    linarith
  have hLocalBound : ∀ x ∈ ball basePoint25 r, ∀ s ∈ closedBall s₀ ρ,
      ‖evalAt4 Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (basePoint25, s₀)‖ ≤ ρ := by rw [norm_pair_sub_eq_max]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (basePoint25, s₀)‖ := hEqnLip _ _ (hd.trans hRhoLeOne) hBaseDist
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd hMPos15.le
      _ ≤ _ := hMRhoLe
  have hNormPairSub : ∀ x y : ComplexVec n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [norm_pair_sub_eq_max, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have hEvalBound : ∀ x ∈ ball basePoint25 r, ‖evalAt4 Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := hEvalLip (x, s₀) (basePoint25, s₀) (by rw [hNormPairSub]; linarith) hBaseDist
    rw [hp1, sub_zero, hNormPairSub] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le hMPos15.le)
  have hstart : ∀ x ∈ ball basePoint25 r, 2 * ‖evalAt4 Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (hEvalBound x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [hRhoDef2, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right hEpsLeLam hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have hAux63 : 2 * ‖evalAt4 Z.eqn (x, s₀)‖ * (4 * M) = ‖evalAt4 Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball basePoint25 r, ∀ y ∈ ball basePoint25 r, ∀ s ∈ closedBall s₀ ρ,
      ‖evalAt4 Z.eqn (x, s) - evalAt4 Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (basePoint25, s₀)‖ ≤ 1 := by rw [norm_pair_sub_eq_max]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (basePoint25, s₀)‖ ≤ 1 := by rw [norm_pair_sub_eq_max]; exact max_le (by linarith) (by linarith)
    have := hEvalLip _ _ h1 h2
    rwa [hNormPairSub] at this
  obtain ⟨t, htd, ht⟩ := HolomorphicImplicitFunction2.exists_implicit_root_quantitative (F := fun q : ComplexVec n × ℂ => evalAt4 Z.eqn q)
    (F' := fun q => evalAt4 Z.eqn.derivative q) (differentiable_eval_two_params_vars Z.eqn)
    (fun x s => hasDerivAt_eval2 Z.eqn x s) hLamNe3 hLocalBound hstart hlip
  have htCenter : t basePoint25 = s₀ := ((ht basePoint25 (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self hRhoPos.le) hp1).symm
  have hDeltaLe : ∀ ξ ∈ ball basePoint25 r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.additional_joint_input_proof - MvPolynomial.eval basePoint25 Z.additional_joint_input_proof‖ ≤ M * ‖(ξ, s₀) - (basePoint25, s₀)‖ :=
      hDerivLip (ξ, s₀) (basePoint25, s₀) (by rw [hNormPairSub]; linarith) hBaseDist
    rw [hNormPairSub] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval basePoint25 Z.additional_joint_input_proof) (MvPolynomial.eval ξ Z.additional_joint_input_proof)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - basePoint25‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le hMPos15.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [hDeltaEq17]; linarith
    linarith
  have hImplicitFn : Z.IsLocalSection (ball basePoint25 r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := hDeltaLe ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, hRhoPos, ⟨hImplicitFn, htCenter, fun ξ hξ => ⟨hDeltaLe ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have hXiNorm := mem_ball_iff_norm.1 hξ
  have hTSpec := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := hEvalBound ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left hEpsLeLam (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, PeriodRepresentation.normalizedPolynomialEval]
  have hEvalPowNeZero : MvPolynomial.eval basePoint25 Z.additional_joint_input_proof ^ e ≠ 0 := pow_ne_zero _ hp.2
  have hXiPowNeZero : MvPolynomial.eval ξ Z.additional_joint_input_proof ^ e ≠ 0 := pow_ne_zero _ (hImplicitFn.2.2 ξ hξ).2
  refine (norm_div_sub_div_le _ _ _ _ hEvalPowNeZero hXiPowNeZero).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (basePoint25, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [norm_pair_sub_eq_max]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have hDistLeOne : ‖(ξ, t ξ) - (basePoint25, s₀)‖ ≤ 1 := by
    rw [norm_pair_sub_eq_max]; exact max_le (by linarith) hτ1
  have ha := (hSLip i (ξ, t ξ) (basePoint25, s₀) hDistLeOne hBaseDist).trans (mul_le_mul_of_nonneg_left hd hMPos15.le)
  have hc : ‖MvPolynomial.eval basePoint25 Z.additional_joint_input_proof ^ e - MvPolynomial.eval ξ Z.additional_joint_input_proof ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval basePoint25 Z.additional_joint_input_proof ^ e - MvPolynomial.eval ξ Z.additional_joint_input_proof ^ e‖ ≤
        M * ‖(basePoint25, s₀) - (ξ, s₀)‖ := hLipA (basePoint25, s₀) (ξ, s₀) hBaseDist (by rw [hNormPairSub]; linarith)
    rw [hNormPairSub, norm_sub_rev basePoint25 ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hXiNorm.le hMPos15.le)
  exact quotient_error_le_half e hM1 hr.le hε0 hEpsLeOne5 hDeltaEq17 (by linarith [hDeltaLe ξ hξ]) hτ hRadiusSmall (norm_nonneg _) ha (hSBound12 i)
    (norm_nonneg _) hc


private theorem exists_uniform_branch_radius_bound2 (Z : PeriodRepresentation n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.periodPoints2, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ^ K / (C * (2 + normSq2 p.1) ^ D) →
      ∃ t : ComplexVec n → ℂ, ∃ ρ > 0, (Z.IsLocalSection (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ ∧
          ‖Z.normalizedPolynomialEval S e (ξ, t ξ) - Z.normalizedPolynomialEval S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → evalAt4 Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.hBezout4
  obtain ⟨lipConst, lipExp, hBoundsSpec, hLipBound⟩ := uniform_eval_and_lipschitz_bounds
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.additional_joint_input_proof, Polynomial.C (Z.additional_joint_input_proof ^ e), B])
  obtain ⟨rootConst, rootExp, hCAux, hRoot⟩ := exists_root_bound_of_monic Z.eqn Z.monic
  have hCPos : 0 < lipConst := by linarith
  refine ⟨2 ^ (e + 4) * (lipConst * (2 + rootConst) ^ lipExp) ^ (2 * e + 4), (rootExp + 1) * lipExp * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos hCPos (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨basePoint25, s₀⟩ hp r hr hW
  dsimp only at hW ⊢
  have hp1 : evalAt4 Z.eqn (basePoint25, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + normSq2 basePoint25 := two_le_two_add_sq_norm basePoint25
  set u := 2 + normSq2 basePoint25 with huDef
  set W := 1 + ‖(basePoint25, s₀)‖ with hWDef2
  have hWOne : 1 ≤ W := by linarith [norm_nonneg (basePoint25, s₀)]
  have hWBound : W ≤ (2 + rootConst) * u ^ (rootExp + 1) := by
    have h1 : ‖(basePoint25, s₀)‖ ≤ ‖basePoint25‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg basePoint25])
    have h2 : 1 + ‖basePoint25‖ ≤ u := one_add_norm_le_two_add_sq_norm basePoint25
    have h3 : ‖s₀‖ ≤ rootConst * u ^ rootExp :=
      (hRoot basePoint25 s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 rootExp) hCAux)
    have h4 : u ≤ u ^ (rootExp + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (rootExp + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : rootConst * u ^ rootExp ≤ rootConst * u ^ (rootExp + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hCAux
    have hAux63 : 0 ≤ u ^ (rootExp + 1) := by positivity
    nlinarith
  set M := lipConst * W ^ lipExp with hMDef4
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hBoundsSpec (one_le_pow₀ hWOne)
  have hMPos15 : 0 < M := by linarith
  have hPowBound : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (lipConst * (2 + rootConst) ^ lipExp) ^ (2 * e + 4) * u ^ ((rootExp + 1) * lipExp * (2 * e + 4)) := by
    have : M ≤ lipConst * (2 + rootConst) ^ lipExp * u ^ ((rootExp + 1) * lipExp) := by
      rw [hMDef4, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hWBound lipExp) hCPos.le
    rw [mul_assoc, pow_mul _ ((rootExp + 1) * lipExp), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMPos15.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval basePoint25 Z.additional_joint_input_proof‖ with hDelta2
  have hDeltaPos17 : 0 < δ := norm_pos_iff.mpr hp.2
  have hBaseDist : ‖(basePoint25, s₀) - (basePoint25, s₀)‖ ≤ 1 := by simp
  have hEvalLip : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖evalAt4 Z.eqn q - evalAt4 Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (hLipBound (Sum.inr 0) (basePoint25, s₀) q q' hq hq').2
  have hEqnLip : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖evalAt4 Z.eqn.derivative q - evalAt4 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (hLipBound (Sum.inr 1) (basePoint25, s₀) q q' hq hq').2
  have hDerivLip : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.additional_joint_input_proof - MvPolynomial.eval q'.1 Z.additional_joint_input_proof‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖evalAt4 (Polynomial.C Z.additional_joint_input_proof) q - evalAt4 (Polynomial.C Z.additional_joint_input_proof) q'‖ ≤ M * ‖q - q'‖ :=
      (hLipBound (Sum.inr 2) (basePoint25, s₀) q q' hq hq').2
    rwa [eval_params_vars_const, eval_params_vars_const] at h
  have hLipA : ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.additional_joint_input_proof ^ e - MvPolynomial.eval q'.1 Z.additional_joint_input_proof ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖evalAt4 (Polynomial.C (Z.additional_joint_input_proof ^ e)) q - evalAt4 (Polynomial.C (Z.additional_joint_input_proof ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (hLipBound (Sum.inr 3) (basePoint25, s₀) q q' hq hq').2
    rwa [eval_params_vars_const, eval_params_vars_const, map_pow, map_pow] at h
  have hSLip : ∀ i, ∀ q q' : ComplexVec n × ℂ, ‖q - (basePoint25, s₀)‖ ≤ 1 → ‖q' - (basePoint25, s₀)‖ ≤ 1 →
      ‖evalAt4 (S i) q - evalAt4 (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (hLipBound (Sum.inl i) (basePoint25, s₀) q q' hq hq').2
  have hBBound : ‖evalAt4 B (basePoint25, s₀)‖ ≤ M := (hLipBound (Sum.inr 4) (basePoint25, s₀) _ _ hBaseDist hBaseDist).1
  have hSBound12 : ∀ i, ‖evalAt4 (S i) (basePoint25, s₀)‖ ≤ M := fun i => (hLipBound (Sum.inl i) (basePoint25, s₀) _ _ hBaseDist hBaseDist).1
  have hDeltaLeM : δ ≤ M := by
    have h : ‖evalAt4 (Polynomial.C Z.additional_joint_input_proof) (basePoint25, s₀)‖ ≤ M := (hLipBound (Sum.inr 2) (basePoint25, s₀) _ _ hBaseDist hBaseDist).1
    rwa [eval_params_vars_const] at h
  set lam := evalAt4 Z.eqn.derivative (basePoint25, s₀) with hLamDef2
  have hEvalFactor : MvPolynomial.eval basePoint25 Z.additional_joint_input_proof = evalAt4 B (basePoint25, s₀) * lam := by
    have h := congrArg (fun Q => evalAt4 Q (basePoint25, s₀)) hAB
    simp only [evalAt4, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have hDeltaLeMul : δ ≤ M * ‖lam‖ := by
    rw [hDelta2, hEvalFactor, norm_mul]; exact mul_le_mul_of_nonneg_right hBBound (norm_nonneg _)
  have hLamNe3 : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at hDeltaLeMul; linarith
  set ε := δ / M with hEpsDef6
  have hε0 : 0 < ε := div_pos hDeltaPos17 hMPos15
  have hEpsLeOne5 : ε ≤ 1 := (div_le_one hMPos15).2 hDeltaLeM
  have hEpsLeLam : ε ≤ ‖lam‖ := (div_le_iff₀ hMPos15).2 (by linarith [hDeltaLeMul])
  have hDeltaEq17 : δ = ε * M := by rw [hEpsDef6]; field_simp
  have hRadiusSmall : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have hConstPos : 0 < 2 ^ (e + 4) * (lipConst * (2 + rootConst) ^ lipExp) ^ (2 * e + 4) * u ^ ((rootExp + 1) * lipExp * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos hCPos (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left hPowBound hr.le).trans ((le_div_iff₀ hConstPos).1 hW)
    rw [hDeltaEq17, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos hMPos15 _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact local_branch_of_quantitative_bounds Z N e S hp hr hM1 hε0 hEpsLeOne5 hDeltaEq17 hEpsLeLam hRadiusSmall hEvalLip hEqnLip hDerivLip hLipA hSLip hSBound12

theorem common_pointwise_input : RootMonodromy := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := exists_uniform_branch_radius_bound2 Z N e S
  obtain ⟨C₀, D₀, hBound⟩ := exists_polynomial_bound_on_period_points Z
  refine ⟨period_points_nonempty Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ := norm_pos_iff.mpr hp.2
    have hu := two_le_two_add_sq_norm p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ^ K / (C * (2 + normSq2 p.1) ^ D) := by
      have : 0 < 2 + normSq2 p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : ComplexVec n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ^ K /
          (C * (2 + normSq2 p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : ComplexVec n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ^ K /
          (C * (2 + normSq2 p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : ComplexVec n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : ComplexVec n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : ComplexVec n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : ComplexVec n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨hqFst2, hqSnd, hq3, hq4⟩ hq
    rw [huniq q.1 hqFst2 q.2 hqSnd hq.1, huniq q.1 hqFst2 (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [EventualExponentChoice.eventually_exponent_bounds C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ := norm_pos_iff.mpr hp.2
    have hu := two_le_two_add_sq_norm p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (hBound p hp).1
    refine ⟨h2, (hBound p hp).2.trans h1, ?_⟩
    have hGapPos : 0 < Z.scaledEvalPower a p.1 := by
      have : 0 < 2 + normSq2 p.1 := by linarith
      unfold PeriodRepresentation.scaledEvalPower; positivity
    obtain ⟨t, ρ, hρ, hLoc, -⟩ := hloc p hp (Z.scaledEvalPower a p.1) hGapPos h3
    exact ⟨t, hLoc⟩

end ArithmeticCore.Hyperbolic2
