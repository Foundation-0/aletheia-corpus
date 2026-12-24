/- Reading edition
Relates theta series to translated theta characteristics and proves that ratios at nonzero
even level separate distinct points of a fundamental region outside a null set.
-/

import P.Periods.T.ThetaSeriesDirectionalDerivatives
import P.Periods.L.LevelTwoThetaDifferentialCriterion
import P.Periods.E.EntireFunctionZeroSets

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem thetaSeries_remaining_eq (h : CellAssignment Ω) (a : V (Fin g)) (b : LayeredIndex (Fin g) M) :
    thetaSeries M Ω (remaining_condition Ω a) b = ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * thetaCharacteristicPhase b * translateWitt 1 (point2 b) (thetaChar Ω) a := by
  have e := congrFun (right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) h b) (.inl (.inl true))
  simp only [thetaJetEntry, combinedThetaValue, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4,
    thetaJetWeight, one_mul] at e
  rw [e, translate_theta_char_eq_tsum h.1, mul_mul_mul_comm, ← ex_add2, neg_add_cancel, ex_zero2, one_mul]

theorem exists_common_theta_series_factor (h : CellAssignment Ω) (a : V (Fin g)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ b : LayeredIndex (Fin g) M, thetaSeries M Ω (remaining_condition Ω a) b = d * thetaCharacteristicPhase b * trivialAbelianVariety M Ω a b := by
  exact ⟨_, ex_ne_zero2 _, fun b => by rw [thetaSeries_remaining_eq h, theta_const_eq_translate h]⟩

theorem differentiable_theta_series (h : CellAssignment Ω) (b : LayeredIndex (Fin g) M) :
    Differentiable ℂ fun z => thetaSeries M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.holomorphic.translateWitt h (point2 b)
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have e : (fun z => thetaSeries M Ω z b) = fun z => thetaCharacteristicPhase b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, thetaSeries_remaining_eq h, f₂, ofReal_one, one_mul, mul_mul_mul_comm, ← ex_add2, neg_add_cancel,
      ex_zero2, one_mul]
  rw [e]
  exact f₁.const_mul _

theorem theta_series_ne_zero (h : CellAssignment Ω) (b : LayeredIndex (Fin g) M) : (fun z => thetaSeries M Ω z b) ≠ 0 := by
  refine fun e => h.thetaChar_ne_zero (funext fun a => ?_)
  have e₁ := congrFun e (remaining_condition Ω (a - point2 b))
  rw [thetaSeries_remaining_eq h, translateWitt, sub_add_cancel] at e₁
  simpa [thetaCharacteristicPhase, ex_ne_zero2] using e₁

private theorem translate_eq_of_proportional_values (h : CellAssignment Ω) (hM : M ≠ 0) {a a' : V (Fin g)} {c : ℂ}
    (e : trivialAbelianVariety M Ω a = c • trivialAbelianVariety M Ω a') (u : (Fin g → ℤ) × (Fin g → ℤ)) :
    translateWitt 1 (scaledShiftPoint M u) (thetaChar Ω) a = c * translateWitt 1 (scaledShiftPoint M u) (thetaChar Ω) a' := by
  have : NeZero M := ⟨hM⟩
  obtain ⟨r, hr⟩ := reduce2 (m := M) u
  obtain ⟨v, hv⟩ := hr 0
  have e₀ : up (0 : LayeredIndex (Fin g) M) = 0 := by ext <;> simp [up]
  rw [e₀, zero_add, zero_add] at hv
  have e₁ : scaledShiftPoint M u = point2 r + localShiftPoint v := by
    rw [scaledShiftPoint, hv, latticePoint_add, latticePoint_zsmul, smul_add, torsionPoint_eq_inv_smul, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hM)]
  have e₂ := translate_translate2 1 (point2 r) (localShiftPoint v) (thetaChar Ω)
  rw [h.translate_lattice_thetaChar, translate_smul] at e₂
  have e₃ := congrFun e r
  rw [Pi.smul_apply, theta_const_eq_translate h, theta_const_eq_translate h, smul_eq_mul] at e₃
  have e₄ := congrFun e₂ a
  have e₅ := congrFun e₂ a'
  simp only [Pi.smul_apply, smul_eq_mul] at e₄ e₅
  rw [e₁]
  refine mul_left_cancel₀ (ex_ne_zero ((1 : ℝ) * sym (localShiftPoint v) (point2 r))) ?_
  rw [mul_left_comm, ← e₄, ← e₅, e₃, mul_left_comm]

theorem sub_eq_level_smul_of_proportional (h : CellAssignment Ω) (hM : M ≠ 0) (h₂ : Even M) {a a' : V (Fin g)} {c : ℂ}
    (e : trivialAbelianVariety M Ω a = c • trivialAbelianVariety M Ω a') : ∃ l, a - a' = (M : ℝ) • localShiftPoint l := by
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨j, hj⟩ := h₂
  have hShift (u) (t : LayeredIndex (Fin g) 2) : scaledShiftPoint M (u + (j : ℤ) • up t) = scaledShiftPoint M u + point2 t := by
    rw [scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_zsmul, smul_add, torsionPoint_eq_inv_smul, smul_smul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ M₀, hj]
    push_cast
    ring
  have zero : scaledShiftPoint M (0 : (Fin g → ℤ) × (Fin g → ℤ)) = 0 := by rw [scaledShiftPoint, latticePoint_zero, smul_zero]
  obtain ⟨m, hm⟩ := h.exists_lattice_of_levelTwo_proportional (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun t => by
    have e₁ := translate_eq_of_proportional_values h hM e (0 + (j : ℤ) • up t)
    rw [hShift, zero, zero_add] at e₁
    simpa only [Transcendence.K.scaledTranslatedThetaChar, Nat.cast_ofNat, smul_inv_smul₀ (two_ne_zero' ℝ), Pi.smul_apply, smul_eq_mul] using e₁)
  have ha : a = a' + localShiftPoint ((2 : ℤ) • m) := by
    rw [inv_smul_eq_iff₀ two_ne_zero, smul_add, smul_inv_smul₀ two_ne_zero] at hm
    rw [hm, latticePoint_zsmul, Int.cast_ofNat]
  set l := (2 : ℤ) • m with hl
  have phase (u) : (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (localShiftPoint l) a' : ℝ)) *
      ex ((2 * sym (scaledShiftPoint M u) (localShiftPoint l) : ℝ) : ℂ) = c := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h even_two two_ne_zero (a' + scaledShiftPoint M u))
    have e₁ := translate_eq_of_proportional_values h hM e (u + (j : ℤ) • up t)
    rw [hShift, ha, translateTheta_add_lattice h] at e₁
    have n₁ : translateWitt 1 (scaledShiftPoint M u + point2 t) (thetaChar Ω) a' ≠ 0 := by
      rw [theta_const_eq_translate h, translateWitt, add_assoc] at ht
      exact mul_ne_zero (ex_ne_zero _) (right_ne_zero_of_mul ht)
    have e₂ : sym (point2 t) (localShiftPoint l) = sym (localShiftPoint (up t)) (localShiftPoint m) := by
      rw [hl, latticePoint_zsmul, torsionPoint_eq_inv_smul, sym_smul_left, sym_smul_right]
      push_cast
      ring
    rw [← mul_right_cancel₀ n₁ e₁, sym_add_left, e₂, sym_latticePoint]
    congr 1
    refine (ex_eq_of_sub_even ((up t).1 ⬝ᵥ m.2 - (up t).2 ⬝ᵥ m.1) ?_).symm
    push_cast
    ring
  have int (u) : ∃ k : ℤ, sym (localShiftPoint u) (localShiftPoint l) = M * k := by
    have e₁ := (phase u).trans (phase 0).symm
    rw [zero, sym_swap (localShiftPoint l) 0, sym_zero_right, neg_zero, mul_zero, ofReal_zero, ex_zero,
      mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (ex_ne_zero _))] at e₁
    obtain ⟨k, hk⟩ := exists_int_of_ex_two_mul e₁
    rw [scaledShiftPoint, sym_smul_left, inv_mul_eq_iff_eq_mul₀ M₀] at hk
    exact ⟨k, hk⟩
  choose k₂ hk₂ using fun i => int (Pi.single i 1, 0)
  choose k₁ hk₁ using fun i => int (0, Pi.single i 1)
  refine ⟨(-k₁, k₂), ?_⟩
  rw [ha, add_sub_cancel_left]
  ext i
  · have := hk₁ i
    rw [latticePoint_single_snd] at this
    simp [sym, localShiftPoint] at this ⊢
    linarith
  · have := hk₂ i
    rw [latticePoint_single_fst] at this
    simpa [sym, localShiftPoint] using this

theorem theta_ratios_separate_off_null_set (h : sourceSiegel Ω) (hM : M ≠ 0) (h₂ : Even M) (b : ThetaCharacteristic g M) :
    ∃ Z : Set (Fin g → ℂ), MeasureTheory.volume Z = 0 ∧ (∀ z ∉ Z, thetaSeries M Ω z b ≠ 0) ∧
      ∀ p q p' q' : Fin g → ℝ, (∀ j, p j ∈ Set.Ico (0 : ℝ) M ∧ q j ∈ Set.Ico (0 : ℝ) M) →
        (∀ j, p' j ∈ Set.Ico (0 : ℝ) M ∧ q' j ∈ Set.Ico (0 : ℝ) M) → ∀ z ∉ Z, ∀ z' ∉ Z,
          z = (fun j => (p j : ℂ)) + Ω *ᵥ (fun j => (q j : ℂ)) → z' = (fun j => (p' j : ℂ)) + Ω *ᵥ (fun j => (q' j : ℂ)) →
          z ≠ z' → ∃ c, thetaSeries M Ω z c / thetaSeries M Ω z b ≠
            thetaSeries M Ω z' c / thetaSeries M Ω z' b := by
  refine ⟨_, volume_zero_set_eq_zero (differentiable_theta_series (M := M) h b) (theta_series_ne_zero h b),
    fun _ hz => hz, fun p q p' q' hp hp' z hz z' hz' hLeftEq hRightEq ne => ?_⟩
  by_contra hc
  push Not at hc
  have hZEq9 : z = remaining_condition Ω (q, p) := hLeftEq.trans (add_comm _ _)
  have hZPrimeEq2 : z' = remaining_condition Ω (q', p') := hRightEq.trans (add_comm _ _)
  obtain ⟨d, d₀, hd⟩ := exists_common_theta_series_factor (M := M) h (q, p)
  obtain ⟨d', -, hd'⟩ := exists_common_theta_series_factor (M := M) h (q', p')
  rw [← hZEq9] at hd
  rw [← hZPrimeEq2] at hd'
  obtain ⟨l, hl⟩ := sub_eq_level_smul_of_proportional h hM h₂ (a := (q, p)) (a' := (q', p'))
    (c := d' * thetaSeries M Ω z b / (d * thetaSeries M Ω z' b)) (funext fun c => by
      have e := hc c
      have n₁ : thetaSeries M Ω z b ≠ 0 := hz
      have n₂ : thetaSeries M Ω z' b ≠ 0 := hz'
      have n₃ : thetaCharacteristicPhase c ≠ 0 := ex_ne_zero2 _
      rw [div_eq_div_iff n₁ n₂, hd c, hd' c] at e
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero d₀ n₂)]
      exact mul_left_cancel₀ n₃ (by linear_combination e))
  have key {x y : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) M) (hy : y ∈ Set.Ico (0 : ℝ) M) (e : x - y = M * k) :
      x = y := by
    have M₀ : (0 : ℝ) < M := hx.1.trans_lt hx.2
    have k₁ : (k : ℝ) < 1 := lt_of_mul_lt_mul_left (by linarith [hx.2, hy.1]) M₀.le
    have k₂ : (-1 : ℝ) < k := lt_of_mul_lt_mul_left (by linarith [hx.1, hy.2]) M₀.le
    have k₀ : k = 0 := by
      have : k < 1 := by exact_mod_cast k₁
      have : -1 < k := by exact_mod_cast k₂
      omega
    simpa [k₀, sub_eq_zero] using e
  have e₁ : q = q' := funext fun i => key (hp i).2 (hp' i).2 (congrFun (congrArg Prod.fst hl) i)
  have e₂ : p = p' := funext fun i => key (hp i).1 (hp' i).1 (congrFun (congrArg Prod.snd hl) i)
  exact ne (by rw [hLeftEq, hRightEq, e₁, e₂])

end PeriodLatticeRealization
