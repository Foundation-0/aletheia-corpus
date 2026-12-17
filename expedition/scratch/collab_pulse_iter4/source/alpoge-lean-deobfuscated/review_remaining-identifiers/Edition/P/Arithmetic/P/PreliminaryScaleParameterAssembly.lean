/- Reading edition
Combines the supplied scale estimates and auxiliary hypotheses with preliminary bounds on
the parameters b, C, J, t, and Q.
-/

import P.Arithmetic.S.SquareRootAndHeightErrorBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem parameter_bounds_of_preconditions : primePowerTransvectionReduction := by
  intro hWindowData stepOne stepTwo A d n S b C J t Q pre
  have exists_int_mul_isIntegral : WindowWeightTheory.DatumOfGeodesicProfile := by
    have h := hWindowData.fib; unfold WindowWeightTheory.CoreTransvectionFiberLaws at h; casesm* _ ∧ _; assumption
  have hFiberCondition : WindowWeightTheory.LeftEstimate := by
    have h := hWindowData.fib; unfold WindowWeightTheory.CoreTransvectionFiberLaws at h; casesm* _ ∧ _; assumption
  have hFiberProperty : WindowWeightTheory.FiltrationInterpolation := by
    have h := hWindowData.fib; unfold WindowWeightTheory.CoreTransvectionFiberLaws at h; casesm* _ ∧ _; assumption
  have hRepLaw : ApproximationMono := by
    have h := hWindowData.rep; unfold DegreeTransferLaws at h; casesm* _ ∧ _; assumption
  have hRepTransfer : WittRepresentationSmul := by
    have h := hWindowData.rep; unfold DegreeTransferLaws at h; casesm* _ ∧ _; assumption
  have hEstimateLaw : mostPrimesMonotonicity := by
    have h := hWindowData.isWellFormed; unfold limitEstimateLaws at h; casesm* _ ∧ _; assumption
  have hLimitEstimate : mostPrimesOfLogWeightedBound := by
    have h := hWindowData.isWellFormed; unfold limitEstimateLaws at h; casesm* _ ∧ _; assumption
  have hRepAux2 : WindowWeightTheory.TransvectionWittRepresentationBound := hWindowData.window_weight_conclusion
  have hpb := stepOne S b C J t Q pre
  have hMainBound := stepTwo S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.Q_lower_bound
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have hTLarge : 4000 ≤ t := hpb.1
  have hOneLeT : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.hundred_le_lam.powerBound3]
  have hPowLeLam : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have hEightQPowLe : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hOneLeQ (by norm_num)
      _ ≤ t := pre.t_lower_bound
  have hTLePow : t ≤ t ^ b := le_self_pow₀ hOneLeT (by have := pre.hundred_le_lam.twenty_le_b; omega)
  have hQPowLeT : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ hOneLeQ (by norm_num)).trans pre.t_lower_bound
  have hOneLeQPow2 : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ hOneLeQ
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have hScaleEq : (frameValueContext S b J t Q).invLogPow 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have hSqrtLeScale : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    two_add_sqrt_le_div pre.hundred_le_lam.twenty_le_b (one_le_pow₀ hOneLeQ) hEightQPowLe hPowLeLam hρ (Nat.cast_nonneg _)
  have hLambdaBound7 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine one_add_mul_sqrt_le_div (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.scaled_linear_term_le_fourth_pow
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.isFiniteBasic y := hc.shifted_power_root_bound.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hNNeg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hNInj : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have hNAbsLe : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have hOneLeQPow : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.Q_lower_bound; omega)
  obtain ⟨F⟩ := exists_int_mul_isIntegral Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.hCoordFamily hc.ne hNInj hNAbsLe hOneLeQPow hy hc.hCardBound4.1
  have hEvalAtInt : ∀ u : ℕ, F.withinBounds ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := hNNeg v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ hOneLeQ (by norm_num : 28 ≤ 200)).trans pre.t_lower_bound).trans
      (le_self_pow₀ hOneLeT (by norm_num)))
  have hQPowBounds : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨hOneLeQPow, hQPowLeT.trans (le_self_pow₀ hOneLeT (by norm_num))⟩
  have hQPowLeTPow : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := hQPowLeT.trans (le_self_pow₀ hOneLeT (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    hRepAux2 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.hundred_le_lam pre.bitsBound hc.ne hc.hCoordFamily.1 hy hc.shifted_power_root_bound.2 hsum hc.isPairCompatible hQPowBounds
      hQPowLeTPow hρ hc.hCardBound4.2 (hEvalAtInt u) (height_nat_le hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.widthGap; change z γ + t ^ 2 ≤ z α at this; linarith
    have := mul_exp_neg_sq_le hTLarge hJ1 hpb.2.2.2.2 hQPowLeT hx
    linarith
  refine ⟨fun u => F.eval2 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := hFiberCondition F S ((u : ℤ), 1) hy (hEvalAtInt u)
    refine ⟨⟨hff.1, LocalModels.IsIntegerStep.mono hff.2.1 (le_trans hMainBound.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := hRepTransfer S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine hRepLaw S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, hScaleEq]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, hTauNonneg, hTauBound, hFNextWeight⟩ := hFiberProperty F S hy
      (le_trans (by have := pre.Q_lower_bound; omega) (Nat.le_self_pow (by norm_num) Q)) hNNeg
    have hNormLe : F.UpperStack S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have hEstimate := hLimitEstimate S τ₀ (J ^ (3 / 2 : ℝ)) 1 hTauNonneg one_pos fun s => (hTauBound s).trans hNormLe
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.hundred_le_lam.powerBound3]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : norm2 (F.eval2 (0, 1)).centerByFirstMoment ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      FourPointHeights.centered_norm_le_radius (hFiberCondition F S (0, 1) hy (hEvalAtInt 0)).2.1
    rw [Nat.cast_mul] at hX
    have hHeightLe : norm2 (F.eval2 (0, 1)).centerByFirstMoment / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine hEstimateLaw S _ _ _ _ hEstimate hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [MetricCone.zero_smul']
    · have hValPow : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := hFNextWeight q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [hValPow, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [hScaleEq]
      exact two_mul_add_sqrt_le (Nat.one_le_cast.2 hm) hOneLeQPow2 hHeightLe (Nat.cast_nonneg _) (hTauNonneg q) hq hSqrtLeScale

end ArithmeticCore.E.InfiniteDepthScaling
