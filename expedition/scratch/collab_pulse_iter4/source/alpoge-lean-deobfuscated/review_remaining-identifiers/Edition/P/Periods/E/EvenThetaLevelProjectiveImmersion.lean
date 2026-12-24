/- Reading edition
Establishes projective separation and immersion for nonzero even theta levels and
transports these properties along compatible linear maps satisfying a lattice condition.
-/

import P.Periods.S.SymplecticProjectionsAndThetaZeroSets
import P.Periods.L.LevelTwoThetaDifferentialCriterion

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem mem_period_lattice_iff_shift {z : Fin g → ℂ} : z ∈ periodLattice3 Ω ↔ ∃ l, remaining_condition Ω (localShiftPoint l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      remaining_condition Ω (localShiftPoint (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [remaining_condition, localShiftPoint, hcLe2, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hv⟩ => ⟨_, (e v).symm.trans hv⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiable_theta_level (h : CellAssignment Ω) (N : ℕ) : Differentiable ℂ (thetaLevel N Ω) :=
  differentiableOn_univ.1 (analyticOnNhd_thetaLevel (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem ex_mul_pow_combine (t x y : ℂ) (m : ℕ) : ex t * x * (ex t * y) ^ m = ex ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, PiIExponential.ex_add, one_mul, ex, ex, ← Complex.exp_nat_mul, mul_left_comm (m : ℂ)]
  ring

private theorem level_two_products_in_level_span (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) : ∃ m : ℕ, ∀ b b', ∃ u : LayeredIndex (Fin g) N → ℂ,
    ∀ z, thetaLevel 2 Ω z b * thetaLevel 2 Ω z b' ^ m = ∑ i, u i * thetaLevel N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : scaledTranslatedThetaChar 2 Ω a b * scaledTranslatedThetaChar 2 Ω a b' ^ m =
      ex (N ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * (thetaLevel 2 Ω (remaining_condition Ω a) b * thetaLevel 2 Ω (remaining_condition Ω a) b' ^ m) := by
    simp only [h.shifted_eq_exp_smul, Pi.smul_apply, smul_eq_mul, ex_mul_pow_combine]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => thetaLevel 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((differentiable_theta_level h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ := h.span_bounded_elements_eq_top (F := fun x => scaledTranslatedThetaChar 2 Ω ((N : ℝ)⁻¹ • x) b * scaledTranslatedThetaChar 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [translateWitt, smul_add, inv_smul_smul₀ N₁, h.thetaTorsion_add_lattice even_two, Pi.smul_apply, smul_eq_mul, ex_mul_pow_combine]
      rw [← mul_assoc, ← PiIExponential.ex_add, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm, PiIExponential.sym_smul_left, PiIExponential.sym_smul_left,
        PiIExponential.sym_antisymm]
      convert one_mul _
      convert PiIExponential.ex_zero
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (PiIExponential.ex_ne_zero _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ => (congrArg _ (congrFun (h.shifted_eq_exp_smul N a) i)).trans (mul_left_comm _ _ _)

theorem theta_level_projective_immersion (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) : IsProjectiveLatticeEmbedding (thetaLevel N Ω) (periodLattice3 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have e : ∀ a, thetaLevel N Ω (P a) = ex (-((N : ℂ) ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a))) • scaledTranslatedThetaChar N Ω a := fun a => by
    rw [h.shifted_eq_exp_smul, smul_smul, ← PiIExponential.ex_add, neg_add_cancel, PiIExponential.ex_zero, one_smul, hP]
  have ne : ∀ z, thetaLevel N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (PiIExponential.ex_ne_zero _) (h.thetaTorsion_ne_zero hN N₀ a)
  obtain ⟨m, hm⟩ := level_two_products_in_level_span h hN N₀
  refine ⟨differentiable_theta_level h N, ne, fun z t κ k => ?_, fun z w => ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (theta_level_two_lattice_property h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((theta_level_two_lattice_property h).ne_zero z)
    have b₁ : thetaLevel 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.eq_zero_of_fderiv_levelTwo_proportional (z := z) (c := κ - m * thetaLevel 2 Ω z b' ^ (m - 1) * fderiv ℂ (thetaLevel 2 Ω) z t b' / thetaLevel 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (hasDerivAt_line (differentiable_theta_level h 2) z 0 t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (hasDerivAt_line (differentiable_theta_level h N) z 0 t) i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((theta_level_two_lattice_property h).ne_zero w)
    have key (b) : thetaLevel 2 Ω z b * thetaLevel 2 Ω z b' ^ m = κ * (thetaLevel 2 Ω w b * thetaLevel 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : thetaLevel 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((theta_level_two_lattice_property h).fibre z w).1 ⟨κ * thetaLevel 2 Ω w b' ^ m / thetaLevel 2 Ω z b' ^ m, funext fun b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := mem_period_lattice_iff_shift.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.thetaTorsion_add_lattice hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (PiIExponential.ex_ne_zero _)]⟩

theorem IsIntegralSymplecticEmbedding.exists_transported_theta_immersion (hPos22 : CellAssignment Ω) (h : IsIntegralSymplecticEmbedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • localShiftPoint l) = localShiftPoint l') : ∃ f L, IsProjectiveLatticeEmbedding f L ∧
      (∀ a, remaining_condition Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • localShiftPoint l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ f (remaining_condition Ω' a) = κ • trivialAbelianVariety N Ω (T a) := by
  obtain ⟨P, hP⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨Q, hQ⟩ := h.siegelProof.exists_differential_equiv_rat
  obtain ⟨A, hA⟩ := h.linear
  have E := theta_level_projective_immersion hPos22 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (remaining_condition Ω' a) = remaining_condition Ω ((N : ℝ)⁻¹ • T a) := by
    rw [periodMap_smul, hA]
    simp [B]
  have mem (a) : B (remaining_condition Ω' a) ∈ periodLattice3 Ω ↔ ∃ l, T a = (N : ℝ) • localShiftPoint l := by
    rw [hB, mem_period_lattice_iff_shift, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨thetaLevel N Ω ∘ B, (periodLattice3 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem,
    fun a => ⟨(ex ((N : ℂ) ^ 2 * (hcLe2 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ remaining_condition Ω ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (PiIExponential.ex_ne_zero _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.hNondegenerate16 _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [localShiftPoint]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), ← hPos22.shifted_eq_exp_smul]
    funext b
    rw [theta_const_eq_translate hPos22, Transcendence.K.scaledTranslatedThetaChar, smul_inv_smul₀ N₁]

end PeriodLatticeRealization
