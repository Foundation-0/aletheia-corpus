/- Reading edition
Proves the shear chain step and shows how the degree and order conditions in AbcCriteria
behave under restriction, order-compatible matrix multiplication and block sums.
-/

import P.NumberFields.L.LocalRowOperationsAndBlockShears
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace
open NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

set_option maxHeartbeats 800000 in
theorem shear_chain_step : shearChainStep := by
  intro primeDensityFilter house move hBoxOfIntervalBounds metric gram finish order swap full aux hAuxInput A n L hN 𝒜 σ _ _ _ _ z
      w o α γ Y D c width_params_exist step
    exists_uniform_gram_eq Y₁ hY lift Z hCoordFamily
  obtain ⟨y, ⟨fin, hObj, hD⟩, rep⟩ := lift Z hCoordFamily
  obtain ⟨K, k, un⟩ : ∃ K k, CutParameterBounds.CutParameters L K k := ⟨_, _, CutParameterBounds.parameter_estimates2 hN⟩
  obtain ⟨hSupportLe, hHeightLe, hMuBound, errs, a, fact, hFactAux, weights2⟩ := LiftParameterBounds.parameter_estimates2 hN
  have M := primeDensityFilter L.S
  have ne : α ≠ γ := fun e => by rw [e] at step; omega
  have order' : ∀ β, (o ∘ Equiv.swap α γ) β ≤ n := fun β => width_params_exist.order _
  have sum' : ∑ β, (o ∘ Equiv.swap α γ) β = ∑ β, o β := Equiv.sum_comp (Equiv.swap α γ) o
  obtain ⟨sq, -, -, prods, -⟩ := order L.S o width_params_exist.order
  obtain ⟨sq', weights, -⟩ := order L.S _ order'
  obtain ⟨h0, hHeightMid, hT, below, -, -, -, hHeightLast⟩ := un.height
  obtain ⟨-, -, hRange, space⟩ := un.levelBounds3
  obtain ⟨-, -, ex, x1, hXOneAux⟩ := un.range
  have hNSpec := hN.sizes2.1
  have hCAddFive : (c : ℝ) + 5 ≤ L.U := by exact_mod_cast (show c + 5 ≤ L.U by have := width_params_exist.left_independent_input_proof; omega)
  have hSumLe : ∑ β, o β ≤ L.U := le_of_add_le_left width_params_exist.sum
  have hSumCastLe : ((∑ β, o β : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 hSumLe
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left width_params_exist.card
  have hNCond := hN.piBound2.1
  have hUnitCond := un.hPointwiseEstimate4.1
  have hMuNonneg : 0 ≤ L.μ₁ := by linarith
  have hSystemSpec := L.S.kappa_nonneg3
  have hEpsBound : c * L.ε + 5 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hCAddFive (by linarith))
  have hMuScaled : c * L.μ₁ + 5 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hCAddFive hMuNonneg)
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hBoxForLargeP : ∀ p, L.π ≤ p → L.S.StructuralData Z p :=
      fun p hp P hP => ((hBoxOfIntervalBounds Z _ L.x hCoordFamily).1 L.S width_params_exist.hundred_le_lam P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.piBound2).trans hp)⟩
  have hMinSumLt : ∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) < ∑ β, o β :=
    Finset.sum_lt_sum (fun β _ => min_le_left _ _)
        ⟨α, Finset.mem_univ α, by simp only [Function.comp, Equiv.swap_apply_left]; omega⟩
  have hSwapEq : weightDist L.S (orderIndicator (o ∘ Equiv.swap α γ)) 0 = weightDist L.S (orderIndicator o) 0 :=
    (pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1
        (sq'.trans (sum' ▸ sq.symm))
  obtain ⟨small, hSmallBound, -⟩ := un.norm (weightDist L.S (orderIndicator o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left hSystemSpec (by exact_mod_cast Nat.one_le_of_lt hMinSumLt))
        (sq ▸ mul_le_mul_of_nonneg_right hSumCastLe hSystemSpec)
  have obj : A.AdmissibleData L.ρ L.top y := ⟨fin, hObj, hD.trans (below D c width_params_exist.ht (by linarith))⟩
  have hHeightTrans := h0.trans hT
  have K0 : 0 < L.U ^ 13 := pow_pos (by omega) 13
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast K0
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 K0.ne'
  have split : (L.U : ℝ) ^ 45 * L.top = (L.U ^ 13 : ℕ) * ((L.U : ℝ) ^ 32 * L.top) := by
    push_cast; ring
  have low : ∀ {x : A.M.F}, A.AdmissibleData L.ρ ((L.U : ℝ) ^ 32 * L.top) x → L.S.ActiveKeysBounded x := fun h =>
    ⟨h.1, h.2.1.mono ((Nat.le_mul_of_pos_left _ K0).trans hSupportLe),
      h.2.2.trans (((le_mul_of_one_le_left (by linarith) K1).trans_eq split.symm).trans hHeightLe)⟩
  have hSelfDiscrepancy : IsAdapted (renameFamily2 1 (map_mem2 id Z)) Z L.π :=
    le_trans (show prob (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeCoordinates.prob]) hNCond.le
  have hIdIso : IsRowFormPullback id w w := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, hg2⟩ := exists_uniform_gram_eq Z hCoordFamily
  have quot : ∀ v : Fin (L.U ^ 13), ∃ t : ℤ, ((L.U ^ 13).factorial : ℤ) =
      -(((v : ℕ) : ℤ) + 1) * t := fun v =>
    neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v) v.2)
  choose t ht using quot
  have hTAbs : ∀ v, |(t v : ℝ)| ≤ (L.U ^ 13).factorial := fun v => by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast Nat.factorial_pos _)
        ((abs_dvd _ _).2 (Dvd.intro_left _ (ht v).symm))
  have hFactBound : ∀ Q : ℕ, 0 < Q → ((L.U ^ 13).factorial : ℝ) * Q ≤ Real.exp Y →
      ∃ C : A.SaturatedFiltration (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g (t v * Q) • y,
        A.AdmissibleData (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.eval2 0) ∧
            L.S.IsWittRepresentation Z w (((L.U ^ 13 : ℕ) : ℝ≥0) •
          orderIndicator (o ∘ Equiv.swap α γ)) (C.eval2 0) (((L.U ^ 13 : ℕ) : ℝ≥0) * (c * L.ε + L.ε / 2))
              (90 * L.π)
          (c * L.μ₁ + L.μ₁) := fun Q hQPos hQ => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (L.U ^ 13).factorial * Q := ⟨_, rfl⟩
    have unit := M.mono (M.unit (m : A.CoordPolynomial) (2 * L.J)
        (by rw [hm]; exact_mod_cast (mul_pos (Nat.factorial_pos _) hQPos).ne')
      ((house _ 0).2.1.trans ((house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 m _ (by linarith) (by
        rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact hQ.trans (Real.exp_le_exp.2 hY))))) le_rfl
      (q' := fun P => IsUnit (m : ResidueClosureWittVectors P.1) ∧ ∀ β,
          IsUnit (P.2 (Function.update (1 : σ → A.CoordPolynomial) γ m β))) fun P _ h =>
        ⟨map_intCast P.2 m ▸ h, fun β => by
          rcases eq_or_ne β γ with rfl | hβ
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hβ, Pi.one_apply, map_one]
            exact isUnit_one⟩
    obtain ⟨C, hC⟩ := full L hN Z (scaleRows (Function.update 1 γ m) w) _ (fun _ : Unit => γ)
        (fun _ => α) y
      (fun v => g (t v * Q)) c _ order' (sum' ▸ hSumLe)
          ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ => by
        simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩ obj
      (M.mono (M.and rep unit) le_rfl fun P hP ⟨h, u₁, secondVolume⟩ =>
        ⟨(((swap L.S P Z w o y _ _ hP width_params_exist.order).1 _ secondVolume).2 h).1, fun v => by
          obtain ⟨φ, o₁, o₂⟩ := hg2 (t v * Q) (by
            rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
            exact (mul_le_mul_of_nonneg_right (hTAbs v) (Nat.cast_nonneg _)).trans hQ)
          have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t v * Q)) _ hCoordFamily.1 o₁ o₂
          exact (swap L.S P Z w o _ _ _ hP width_params_exist.order).2 α γ _ _ m ne (by omega)
              (by rw [hm, ht v]; ring) u₁
            ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩⟩)
    obtain ⟨zeroWitness, hZeroWitness⟩ := hC 0 (by simpa using (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 0 (2 * L.J)
                                                     (by linarith) (by
      simpa using (Real.exp_pos _).le)) fun v _ h => by
        have : (0 : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
        omega
    rw [show ∀ w' : σ → 𝒜 → A.CoordPolynomial, addRowsWithCoefficients (fun _ : Unit => γ) (fun _ => α)
        (fun _ => (0 : A.CoordPolynomial)) w' = w' from
      fun w' => by funext β l; simp [addRowsWithCoefficients]] at hZeroWitness
    refine ⟨C, zeroWitness, M.mono (M.and hZeroWitness unit) (by linarith) fun P hP ⟨h, _, secondVolume⟩ => ?_⟩
    have h₁ := (move L.S P Z _ _ _ _ _ hP h).smul ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹
    rw [inv_smul_smul₀ Kne] at h₁
    have h₂ := (move L.S P Z _ _ _ _ _ hP (((swap L.S P Z w _ _ _ _ hP order').1 _ secondVolume).1 h₁)).smul
        (L.U ^ 13 : ℕ)
    rw [← mul_smul, ← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ Kne, one_smul, NNReal.coe_one,
        one_mul] at h₂
    exact ⟨h₂.1, fun E hE => (h₂.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; rfl)⟩
  have hFactorialMulLeExp : ∀ {b : ℝ}, 0 ≤ b → b ≤ Real.exp L.x → ((L.U ^ 13).factorial : ℝ) * b ≤ Real.exp Y :=
      fun hBNonneg hb =>
    (mul_le_mul fact hb hBNonneg (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)
  obtain ⟨C₀, hCZeroSpec, hCZeroLe⟩ := hFactBound 1 one_pos
      (hFactorialMulLeExp (Nat.cast_nonneg _) (by simpa using zero_le_one.trans x1))
  obtain ⟨y', obj', hFinishY⟩ := finish L hN Z Z id _ _ _ _ 1 _ ((L.U : ℝ) ^ 32 * L.top) _ _
      (pos_iff_ne_zero.2 Kne) hCZeroSpec.1
    (hCZeroSpec.2.2.trans_eq (by rw [split, NNReal.coe_natCast])) hCZeroLe
        (hBoxForLargeP _ le_rfl) hCoordFamily.1 hSelfDiscrepancy hIdIso card
    (weights.trans (sum' ▸ hSumCastLe))
  have hLow : L.S.ActiveKeysBounded y := low ⟨fin, hObj, obj.2.2.trans (by linarith)⟩
  obtain ⟨-, prod, ny, -⟩ := metric L.S Z _ _ _ y y' _ _ _ _ _ (hBoxForLargeP _ (by linarith)) hLow
      (low obj') rep hFinishY (by linarith)
  have hMetricSelf := (metric L.S Z _ _ _ y' y' _ _ _ _ _ (hBoxForLargeP _ (by linarith)) (low obj')
      (low obj') hFinishY hFinishY (by linarith)).2.2.1
  rw [prods _ order', hSwapEq, abs_le] at prod
  rw [hSwapEq, abs_le] at hMetricSelf
  rw [abs_le] at ny
  obtain ⟨q, hQ2, qx, -, twist⟩ := aux L hN Z z w o (fun _ : Unit => α)
      (fun _ => γ) y y' g t 1 Y c hCoordFamily
    ⟨width_params_exist.card, width_params_exist.hundred_le_lam, width_params_exist.order, width_params_exist.sum, le_trans (by simp) width_params_exist.ht,
        le_of_add_le_right width_params_exist.left_independent_input_proof⟩
    (by have := width_params_exist.left_independent_input_proof; omega) ⟨by rintro (_ | _) (_ | _) h <;> simp_all, fun _ =>
        Nat.eq_sub_of_add_eq step⟩ obj rep
    hg2 hY
    (Fintype.card_fin _).le (fun v => ⟨Dvd.intro_left _ (ht v).symm,
      (mul_le_mul_of_nonneg_right (hTAbs v) (by positivity)).trans (hFactorialMulLeExp (by positivity) ex)⟩) obj'
          (by linarith [hMetricSelf.2])
    one_ne_zero (by simpa using (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 1 (2 * L.J) (by linarith) (by
      simpa using zero_le_one.trans (x1.trans hXOneAux)))
  have hOneLtQ : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have hFactPos : (0 : ℝ) < (L.U ^ 13).factorial := by exact_mod_cast Nat.factorial_pos _
  have first : ((q : ℕ) : ℝ) ≤ Real.exp Y / (L.U ^ 13).factorial :=
    (le_div_iff₀' hFactPos).2 (hFactorialMulLeExp (by linarith) ((Real.log_le_iff_le_exp (by linarith)).1 qx))
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (hOneLtQ.le.trans first) hOneLtQ
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_add, pow_one] at hi
    linarith
  rw [le_div_iff₀' hFactPos] at lo
  have long : Y - (a + L.x) ≤ m * Real.log (q : ℕ) := by
    have := Real.log_le_log (by positivity) hi.le
    rw [Real.log_div (Real.exp_pos _).ne' hFactPos.ne', Real.log_exp, Real.log_pow, Nat.cast_succ] at this
    linarith [(Real.log_le_iff_le_exp hFactPos).2 fact]
  have hMulLogQLe : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
        lo).trans
      (Real.exp_le_exp.2 hY)
  have hMulLogQNonneg : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨hTwist, hTwistAux⟩ := twist m m0
  obtain ⟨C, hCSpec, hCBound⟩ := hFactBound ((q : ℕ) ^ m) (pow_pos q.2.pos m) (by rwa [Nat.cast_pow])
  have law := hN.sharp_inequalities_and_all_degrees.1.auxiliary_structure_of_components C q 0 _ 0 ((m : ℝ≥0) • y) (fin.smul _) (hObj.smul m) (by omega)
      (fun v => by omega)
    (by rw [pow_zero]; exact isCoprime_one_right) (by
      have : NumberField.house (0 : A.F) = 0 := by simpa using house_intCast (K := A.F) 0
      simp [this])
  rw [show vectorJet C 0 ((q : ℕ) ^ 0) = C.eval2
      0 by rw [vectorJet, LocalExpansionData.SaturatedFiltration.eval2, pow_zero, Nat.cast_one], Nat.cast_zero, zero_mul,
    zero_mul, add_zero, add_assoc] at law
  have hScaled : L.S.ActiveKeysBounded (((L.U ^ 13 : ℕ) : ℝ≥0) • y') := ⟨obj'.1.smul _, (obj'.2.1.smul _).mono hSupportLe, by
    rw [← A.defect_translate _ 0, A.D_smul_translate, NNReal.coe_natCast]
    exact ((mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _)).trans_eq split.symm).trans hHeightLe⟩
  have hMetricBound2 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (hBoxForLargeP _ (by linarith))
      ⟨hCSpec.1, hCSpec.2.1.mono hSupportLe, hCSpec.2.2.trans hHeightLe⟩
    hScaled hCBound (M.mono hFinishY le_rfl fun P hP h => (move L.S P Z _ _ y' _ _ hP
      ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul _) (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at hMetricBound2
  have ones : ∑ _v : Fin (L.U ^ 13), (1 : ℝ≥0) = (L.U ^ 13 : ℕ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have tr := hN.low.2.2.1
  have hDInvariant : ∀ a : finiteRenamingGroup, A.D (a • y) = A.D y := fun a => A.D_modularAction a fin
  have total := hAuxInput q y y' _ _ (fun v => g (t v * ((q : ℕ) ^ m : ℕ))) (fun _ => 1) m _ _
      (5 * (L.U * L.ε)) 0 _
    (law.trans (add_le_add le_rfl errs)) rfl (fun v => by rw [one_smul, dist_self])
    (fun v => by rw [Nat.cast_pow]; exact hTwistAux v
                   ((mul_le_mul_of_nonneg_right (hTAbs v) (by positivity)).trans lo)) (by
      rw [ones, NNReal.coe_natCast]
      linarith [mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (zero_le_one.trans K1)]) hTwist
  rw [ones, NNReal.coe_natCast, mul_zero, zero_mul, add_zero,
      Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => hDInvariant _, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at total
  have bracket : pairing2 y.centerByFirstMoment y'.centerByFirstMoment + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - norm2 y.centerByFirstMoment ^ 2 + 2 *
      (5 * (L.U * L.ε)) * norm2 y.centerByFirstMoment ≤
      -L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U / 10 := by
    have drop := mul_le_mul_of_nonneg_right
        (show ((∑ β, min (o β) ((o ∘ Equiv.swap α γ) β) : ℕ) : ℝ) + 1 ≤ (∑ β, o β : ℕ) by
      exact_mod_cast hMinSumLt) hSystemSpec
    rw [← sq] at drop
    generalize weightDist L.S (orderIndicator o) 0 = r at drop small hSmallBound ny prod
    have e1 : 1 ≤ L.U * L.ε := by linarith
    have b₁ := mul_le_mul_of_nonneg_right (show c * L.ε ≤ L.U * L.ε by linarith)
        (show 0 ≤ r by linarith)
    have b₂ := mul_le_mul (show c * L.ε + L.ε / 2 + L.ε / 2 ≤ L.U * L.ε by linarith)
      (show r + 2 * (c * L.ε) ≤ 2 * r by linarith) (by linarith) (by linarith)
    have b₃ := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ norm2 y.centerByFirstMoment by linarith [ny.1]) 2
    have b₄ := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith)
        (zero_le_one.trans e1)
    have hScaledNormLe := mul_le_mul_of_nonneg_right (show norm2 y.centerByFirstMoment ≤ L.U * L.S.lam by linarith [ny.2])
        (zero_le_one.trans e1)
    have b₆ := one_le_mul_of_one_le_of_one_le (show 1 ≤ (L.U : ℝ) * L.S.lam by linarith) e1
    have hSqLeOne : L.S.translateWitt ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) tr
    linarith [prod.2, un.small.1, sq_nonneg (L.U * L.ε),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (L.U * L.ε))]
  have height : A.D (C.eval2 0) ≤
      ((L.U ^ 13 : ℕ) : ℝ≥0) * (L.S.κ * (D - Y) + (c + 1 : ℕ) * L.transferCost + (c + 1 : ℕ) * L.h) := by
    have b₁ := mul_le_mul_of_nonneg_left bracket hMulLogQNonneg
    have b₂ := mul_le_mul_of_nonneg_right hMulLogQLe (show 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U by positivity)
    have b₃ := mul_le_mul_of_nonneg_left long hSystemSpec
    have e : L.transferCost = L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by rw [LiftParameters.transferCost]; ring
    rw [mul_left_comm, ← mul_add, ← mul_add] at total
    rw [NNReal.coe_natCast, Nat.cast_succ]
    exact total.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨x, hXObj, hFinishX⟩ := finish L hN Z Z id _ _ _ _ 1 _ _ _ _
      (pos_iff_ne_zero.2 Kne) hCSpec.1 height hCBound (hBoxForLargeP _ le_rfl) hCoordFamily.1
    hSelfDiscrepancy hIdIso card (weights.trans (sum' ▸ hSumCastLe))
  refine ⟨x, hXObj, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at hFinishX

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

variable {A : LocalExpansionData} {n : ℕ}

private theorem one_hundred_one_le_J {L : LiftParameters A n} (hL : L.ParameterConditions) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have house_pow_le2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul house_pow_le2 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem h_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.h := by
  have := one_hundred_one_le_J hL
  unfold LiftParameters.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem transfer_cost_eq_U_sq_mul_h {L : LiftParameters A n} (hL : L.ParameterConditions) : L.transferCost = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.sizes2.1; omega : 0 < L.U)
  unfold LiftParameters.transferCost LiftParameters.h
  field_simp

private theorem transfer_cost_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.transferCost := by
  rw [transfer_cost_eq_U_sq_mul_h hL]
  exact mul_nonneg (by positivity) (h_nonneg hL)

private theorem epsilon_nonneg2 (L : LiftParameters A n) : 0 ≤ L.ε := by
  unfold LiftParameters.ε
  positivity

private theorem mu_one_nonneg {L : LiftParameters A n} (hL : L.ParameterConditions) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.levelBounds3.2.2.1

private theorem two_mul_J_le_mu_one {L : LiftParameters A n} (hL : L.ParameterConditions) : 2 * L.J ≤ L.μ₁ := by
  have hAuxBound := one_hundred_one_le_J hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have house_pow_le2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) house_pow_le2
  linarith [hL.levelBounds3.2.2.1]

private theorem is_witt_representation_mono2 (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.IsWittRepresentation Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.IsWittRepresentation Z w a y e' p' m' := by
  unfold IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.ForMostGoodPrimes IntervalDimensionModel.IsFrameApproximationAtPrime at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim2)),
    fun P hP hPCondition => ⟨(hq P hP hPCondition).1, fun E hE => ((hq P hP hPCondition).2 E ?_).trans he⟩⟩
  unfold ModApprox at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem graded_family_of_geodesic_profile (hb : CoordinateShiftProfileEstimates) {L : LiftParameters A n} (hL : L.ParameterConditions) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → IntegerObservable} {z : 𝒜 → ℝ} (hDataZ : JointLawApproximation Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.StructuralData Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have house_pow_le2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hNNonneg : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.piBound2.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hDataZ).1 L.S hz P hP
  unfold ModApprox at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem combine_order_vectors_eq_sum_elim {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    sumWeightVector (orderIndicator (n := n) o) (orderIndicator o') = orderIndicator (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : LiftParameters A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.CoordPolynomial} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem prime_selection_zero_orders (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (hw : ∀ P, IsFrameAtPrime P w) :
    L.AbcCriteria z w 0 0 0 := by
  classical
  have h0 : orderIndicator (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [orderIndicator]
  unfold LiftParameters.AbcCriteria
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem prime_selection_mono (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.AbcCriteria z w o D' c' := by
  classical
  unfold LiftParameters.AbcCriteria at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.kappa_nonneg3
  have h2 := mul_le_mul_of_nonneg_right hc' (transfer_cost_nonneg hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (h_nonneg hL)
  linarith

private theorem prime_selection_decrease_degree (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) :
    L.AbcCriteria z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftParameters.AbcCriteria at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have house_pow_le2 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right house_pow_le2 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hUPos : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.transferCost := by
    unfold LiftParameters.transferCost
    rw [le_div_iff₀ hUPos]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [h_nonneg hL]

private theorem prime_selection_restrict_rows (hlb : BasicLiftProperties) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.AbcCriteria z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftParameters.AbcCriteria at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [orderIndicator, ho q.1 hq]

private theorem prime_selection_matrix_mul [DecidableEq σ] (hDefinable2 : ForMostGoodPrimesLawsHold) (hb : CoordinateShiftProfileEstimates) (hSupportSubset5 : OrderRespectingMatrixInvariance)
    (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c) (g : Matrix σ σ A.CoordPolynomial) (ho : ∀ α, o α ≤ n)
    (hDetUnit22 : g.det ≠ 0) (hLogBound28 : logNorm2 g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β)
    (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.AbcCriteria z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftParameters.AbcCriteria LiftParameters.Lift IntervalDimensionModel.IsWittRepresentation IntervalDimensionModel.IsFrameApproximationAtPrime at *
  intro Z hDataZ
  obtain ⟨y, ⟨compatibility_of_successive_data, hYCondition, hDegY4⟩, hr⟩ := h Z hDataZ
  have hAuxEstimate := graded_family_of_geodesic_profile hb hL hDataZ hz hN
  refine ⟨y, ⟨compatibility_of_successive_data, hYCondition, ?_⟩, ?_⟩
  · push_cast
    linarith [transfer_cost_nonneg hL, h_nonneg hL]
  · have hunit := (hDefinable2 L.S).unit g.det L.J hDetUnit22 hLogBound28
    refine (hDefinable2 L.S).mono ((hDefinable2 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [two_mul_J_le_mu_one hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, hEWitness⟩ := hAuxEstimate P hP
      refine ⟨(hSupportSubset5 L.S P w E₀ o g hP hfr hEWitness.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(hSupportSubset5 L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [epsilon_nonneg2 L]

private theorem prime_selection_restrict_columns (hb : CoordinateShiftProfileEstimates) (hf : RepresentationTransfer) (hSumBound37 : LevelWeightNormAndMassLaws) (hL : L.ParameterConditions)
    (h : L.AbcCriteria z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.CoordPolynomial) (hf' : Function.Injective f) (hw : ∀ α v, tripleForm w α v = tripleForm w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.AbcCriteria (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨box_approx_restrict, -, -, -, -, -, -, hProfileAux, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, exists_renaming_of_common_target⟩ := ArithmeticCore.E.witt_coordinate_laws
  unfold LiftParameters.AbcCriteria LiftParameters.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := hProfileAux ∅ z
  have hV0 : JointLawApproximation V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, total_variation_self])⟩
  have hProfileComp : JointLawApproximation (V ∘ f) (z ∘ f) 0 := box_approx_restrict V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := exists_renaming_of_common_target (V ∘ f) Z' (z ∘ f) 0 0 hProfileComp hZ'
  obtain ⟨y, ⟨compatibility_of_successive_data, -, hDegY4⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.transferCost + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [transfer_cost_nonneg hL, h_nonneg hL]
  have hrep : L.S.IsWittRepresentation V w ((1 : ℝ≥0) • orderIndicator o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact is_witt_representation_mono2 _ hr le_rfl (by linarith [hL.piBound2.1]) le_rfl
  have hoff : IsAdapted (renameFamily2 g (map_mem2 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold IsAdapted at hg ⊢
    exact hg.trans (by linarith [hL.piBound2.1])
  have hWeightRestriction : IsRowFormPullback (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (orderIndicator o q : ℝ) ≤ L.U := (hSumBound37 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (orderIndicator o) y g 1 _ _ _ one_pos compatibility_of_successive_data hD
    hrep (graded_family_of_geodesic_profile hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hWeightRestriction hcard hsum
  refine ⟨y', hy', is_witt_representation_mono2 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [epsilon_nonneg2 L]
  · push_cast
    linarith [mu_one_nonneg hL]

private theorem prime_selection_block_diag (hlb : BasicLiftProperties) (hls : ScaleAssembly) (hL : L.ParameterConditions) (h : L.AbcCriteria z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.CoordPolynomial} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.AbcCriteria z' w' o' D' c')
    (hValid : L.withinBounds (Sum.elim z z') (orderIndicator (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.transferCost) (c + c')) :
    L.AbcCriteria (Sum.elim z z') (blockDiagWeights w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨box_approx_restrict, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.sizes2.1; omega : 2 ≤ L.U)
  have h0 := h_nonneg hL
  have hKMulHLeHalf : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.transferCost / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [transfer_cost_eq_U_sq_mul_h hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hValid.left_independent_input_proof
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hValid.left_independent_input_proof
  unfold LiftParameters.AbcCriteria at *
  intro Z hDataZ
  have hProfileInl : JointLawApproximation (Z ∘ Sum.inl) z 0 := box_approx_restrict Z (Sum.elim z z') 0 hDataZ Function.Embedding.inl
  have hProfileInr : JointLawApproximation (Z ∘ Sum.inr) z' 0 := box_approx_restrict Z (Sum.elim z z') 0 hDataZ Function.Embedding.inr
  obtain ⟨y₁, ⟨hLeftYMem, -, hLeftYCondition⟩, -⟩ := h _ hProfileInl
  obtain ⟨y₂, ⟨hRightYMem, -, hRightYCondition⟩, -⟩ := h' _ hProfileInr
  have n₁ := A.D_nonneg hLeftYMem
  have n₂ := A.D_nonneg hRightYMem
  have hl₁ : L.Lift z w (orderIndicator o) (L.S.κ * D + c * L.transferCost + L.transferCost / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [transfer_cost_nonneg hL]) le_rfl
  have hl₂ : L.Lift z' w' (orderIndicator o') (L.S.κ * D' + c' * L.transferCost + L.transferCost / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [transfer_cost_nonneg hL]) le_rfl
  have e : L.S.κ * D + c * L.transferCost + L.transferCost / 2 + (L.S.κ * D' + c' * L.transferCost + L.transferCost / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.transferCost := by
    push_cast
    ring
  have hRewrittenRelation := hValid
  rw [← e, ← combine_order_vectors_eq_sum_elim o o'] at hRewrittenRelation
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [hKMulHLeHalf c hc])
    (by linarith [hKMulHLeHalf c' hc']) hRewrittenRelation hl₁ hl₂
  rw [e, combine_order_vectors_eq_sum_elim o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hDataZ
  push_cast
  linarith [transfer_cost_nonneg hL]

theorem prime_selection_closure_laws : liftOrderStep := by
  intro hDefinable2 _ hb hf hlb hls hSumBound37 hSupportSubset5 A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨prime_selection_zero_orders hlb hL, fun h => ⟨fun _ _ hD hc => prime_selection_mono hlb hL h hD hc,
    prime_selection_decrease_degree hlb hL h,
    fun g ho hDetUnit22 hLogBound28 hg hz hN => prime_selection_matrix_mul hDefinable2 hb hSupportSubset5 hL h g ho hDetUnit22 hLogBound28 hg hz hN,
    fun f hf' ho => prime_selection_restrict_rows hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => prime_selection_restrict_columns hb hf hSumBound37 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ hValid h' => prime_selection_block_diag hlb hls hL h h' hValid⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
