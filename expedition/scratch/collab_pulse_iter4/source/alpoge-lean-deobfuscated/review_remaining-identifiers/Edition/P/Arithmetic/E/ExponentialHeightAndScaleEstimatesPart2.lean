/- Reading edition
Combines exponential decay, integer height bounds, logarithmic growth estimates, and a
square root error bound for the value context.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependenciesPart2
import P.Arithmetic.V.ValueContextPowerAndErrorArithmeticPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible

theorem mul_exp_le_inv_sqrt {J t k x : ℝ} (hIndexJ : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (hExpLe25 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have hJNonneg : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hIndexJ
  have hInvJNonneg : 0 ≤ J⁻¹ := inv_nonneg.2 hJNonneg.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul hExpLe25 hExpLe25 e0 hInvJNonneg) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem height_neg_nat_le {J : ℝ} (hIndexJ : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have hJNonneg : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hJNonneg, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem sq_mul_log_le {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (hkPos7 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (hPowTLe : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (hExpLe25 : Real.exp (-t) ≤ J⁻¹)
    (hIndexJ : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have hJNonneg : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have hJEqWPow : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJNonneg.le]
    norm_num
  have hOneLeT4 : 1 ≤ t := by linarith
  have hTSqLeW : t ^ 2 ≤ w := (pow_le_pow_right₀ hOneLeT4 (by norm_num)).trans hPowTLe
  have hw1 : 1 ≤ w := (one_le_pow₀ hOneLeT4).trans hTSqLeW
  have hLogJLeT : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp hJNonneg]
    rw [Real.exp_neg] at hExpLe25
    exact (inv_le_inv₀ (Real.exp_pos t) hJNonneg).1 hExpLe25
  rcases Nat.eq_zero_or_pos X with hXZero | hPos3
  · subst hXZero
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hkPos7
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hPos3
  have hOneLeTwoKX : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hWSqLeTenthPow : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have hLogTwoKXLeT : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [hJEqWPow]; linarith)).trans hLogJLeT
  have hLogTwoKXNonneg : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg hOneLeTwoKX
  have hXSqLeWSq : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) hLogTwoKXLeT hLogTwoKXNonneg (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right hTSqLeW (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := hJEqWPow.symm


namespace ValueContext
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n}

theorem inv_log_pow_add_sqrt_le_twice (h : K.Admissible6) (hLamLowerBound : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.invLogPow 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.invLogPow 60 := by
  have hOneLeKRatio : 1 ≤ K.invLogPow 61 := (one_le_div (h.prime_pow_real_pos 61)).2 hLamLowerBound
  have m := h.hundred_mul_inv_log_pow_le_of_lt (i := 60) (j := 61) (by norm_num)
  have hQ := h.prime_pow_real_pos 120
  have hInvTenQPowPos : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.prime_pow_real_pos 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.prime_pow_real_pos 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.n_le_q_real2 (mul_le_mul_of_nonneg_right h.hundred_le_q_real2 hQ.le) (mul_pos (by norm_num) hQ).le h.qpow_pos.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq hInvTenQPowPos.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.invLogPow 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.eventually_lam_pos.le
      _ = K.invLogPow 60 / 10 := by simp only [ValueContext.invLogPow]; ring
  linarith

end ValueContext

theorem scale_estimates_of_preconditions : shiftedTransvectionReduction := by
  intro hScalingLaws hBControl hNormAux A d n S b C J t Q hpre
  have hGeodesicProfile : WindowWeightTheory.DatumOfGeodesicProfile := by have k := hScalingLaws.fib; unfold WindowWeightTheory.CoreTransvectionFiberLaws at k; casesm* _ ∧ _; assumption
  have hFiberAux : WindowWeightTheory.AdaptedOfWithinBounds := by have k := hScalingLaws.fib; unfold WindowWeightTheory.CoreTransvectionFiberLaws at k; casesm* _ ∧ _; assumption
  have hFiberCondition : WindowWeightTheory.LeftEstimate := by have k := hScalingLaws.fib; unfold WindowWeightTheory.CoreTransvectionFiberLaws at k; casesm* _ ∧ _; assumption
  have hRepAux : ApproximationMono := by have k := hScalingLaws.rep; unfold DegreeTransferLaws at k; casesm* _ ∧ _; assumption
  have hRepCondition : WittRepresentationSmul := by have k := hScalingLaws.rep; unfold DegreeTransferLaws at k; casesm* _ ∧ _; assumption
  have hNF : WindowWeightTheory.TransvectionWittRepresentationBound := hScalingLaws.window_weight_conclusion
  have hExactConsequence : IsAdmissibleZeta.growthStatement := hScalingLaws.exact.hPowerLower2
  have hN := hNormAux S b C J t Q hpre
  obtain ⟨hBInitialBound, hLambdaLower, -, htJ, hExpLe25⟩ := hBControl S b C J t Q hpre
  set K := frameValueContext S b J t Q with hK
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.Q_lower_bound : 1 ≤ Q)
  have hQPowLeT : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ hOneLeQ hi).trans hpre.t_lower_bound
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hKCastEqQPow : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have hKkLeT : (K.k : ℝ) ≤ t := hKCastEqQPow ▸ hQPowLeT 122 (by norm_num)
  have hTwoLeKk : 2 ≤ K.k := hN.nodes.1
  have hKPos : 0 < K.k := by omega
  have hQPowLeJ : (Q : ℝ) ^ 60 ≤ J := hN.powerBound3
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ hOneLeQ).trans hQPowLeJ
  have hNineLeJ : (9 : ℝ) ≤ J := by
    have hHundredLeQ : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.Q_lower_bound
    have := pow_le_pow_right₀ hOneLeQ (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have hQPowLeLambda : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (hQPowLeT 61 (by norm_num)).trans ((le_self_pow₀ hOneLeT4 (by norm_num)).trans hLambdaLower)
  intro σ _ _ Z z α γ a y hYConditions
  have hfin : A.isFiniteBasic y := hYConditions.shifted_power_root_bound.1.1
  obtain ⟨F⟩ := hGeodesicProfile Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 hYConditions.hCoordFamily hYConditions.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    hKPos hfin hYConditions.hCardBound4.1
  have hNegSuccPair : ∀ s : ℕ, F.withinBounds (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.eval2 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have hZGammaAddSqLeZAlpha : z γ + t ^ 2 ≤ z α := hYConditions.widthGap
      exact mul_exp_le_inv_sqrt hJ1 (by linarith) hKkLeT hExpLe25 (by linarith)
    have hPairHeightLe : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := height_neg_nat_le hNineLeJ s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      hYConditions.sum.trans ((hQPowLeT 28 (by norm_num)).trans (le_self_pow₀ hOneLeT4 (by norm_num)))
    have hKkLeTNine : (K.k : ℝ) ≤ t ^ 9 := hKkLeT.trans (le_self_pow₀ hOneLeT4 (by norm_num))
    have hKkLeTTen : (K.k : ℝ) ≤ t ^ 10 := hKkLeT.trans (le_self_pow₀ hOneLeT4 (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.hundred_le_lam hpre.bitsBound hYConditions.ne
      hYConditions.hCoordFamily.1 hfin hYConditions.shifted_power_root_bound.2 hsum hYConditions.isPairCompatible ⟨hKPos, hKkLeTNine⟩ hKkLeTTen hρ hYConditions.hCardBound4.2 (hNegSuccPair s) hPairHeightLe
    have fib := hFiberCondition F S (-(s : ℤ), 1) hfin (hNegSuccPair s)
    have h2 := hRepCondition S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hKPos.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine hRepAux S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (ValueContext.inv_log_pow_add_sqrt_le_twice hN hQPowLeLambda hKCastEqQPow) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have hJFifthLeSixth : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have hZeroOneCondition : F.E.IsAdapted (0, 1) := by simpa [intPairToRat] using hFiberAux F (0, 1) (by simpa using hNegSuccPair 0)
    have hNegSOneCondition : F.E.IsAdapted (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [intPairToRat] using hFiberAux F _ (hNegSuccPair s)
    obtain ⟨c, hc1, hCMiddleCond, hc3⟩ := hExactConsequence A d K.k F.E (-(s : ℤ)) u G L a₀ hTwoLeKk (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) hZeroOneCondition hNegSOneCondition hL
    refine ⟨c, hc1, hCMiddleCond, ?_⟩
    have e0 : F.eval2 (-((0 : ℕ) : ℤ),     1) = F.E.eval2 (0, 1) := by simp [WindowWeightTheory.Datum3.eval2, intPairToRat]
    have hGenericFiberCast : F.eval2 (-(s : ℤ), 1) = F.E.eval2 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [WindowWeightTheory.Datum3.eval2, intPairToRat, Int.cast_one]
    show (L : ℝ) * Preliminaries.weightedShiftedRelation A u G     ((F.eval2 (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.eval2 (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.eval2 (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, hGenericFiberCast]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.component2 v]
      exact d.D_modularAction (F.g v) hfin
    have hSumEqKRho : F.E.degree2 = K.k * K.ρ₀ := by
      simp only [LocalModels.Data2.degree2, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have hPowTLe : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ hOneLeT4 (by omega)).trans htJ
    have htail := sq_mul_log_le (by linarith) hKPos hKkLeT hX hPowTLe hExpLe25 hJ1
    have hKJEqJ : K.J = J := rfl
    unfold IsAdmissibleZeta.DegreeBound3
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSumEqKRho, F.H_eq_map_weight, hKJEqJ]
    linarith

end ArithmeticCore.E.InfiniteDepthScaling
