/- Reading edition
Selects a prime with small weighted valuation, deduces coprimality from small norm
valuation, commutes row scaling with combination, and assembles the transfer bound step
with distance estimates.
-/

import P.NumberFields.L.LocalRowOperationsAndBlockShears
import P.Auxiliary.L.LogarithmicPrimeFactorization
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace
open NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)

namespace TransferBound
theorem exists_prime_small_weight {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith

theorem is_coprime_of_padic_val_norm_lt_one {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _

theorem scale_rows_comm_combine {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    scaleRows (fun α => if ∃ β, bot β = α then t else 1) (addRowsWithCoefficients top bot (fun _ => t * N) w) =
      addRowsWithCoefficients top bot (fun _ => N) (scaleRows (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [scaleRows, addRowsWithCoefficients, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]

variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
theorem parameter_estimates2 (h : L.ParameterConditions) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := CutParameterBounds.parameter_estimates2 h
  obtain ⟨hFlatRep, -, hDegree18, -⟩ := LiftParameterBounds.parameter_estimates2 h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hRange23⟩ := un.range
  have hExcept := un.levelBounds3.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, sizeLogCost, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, Db, hHeightCondition⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ hOneLeU hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ hOneLeU
  have hOneLeLam : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have hundred_le_lam : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) hOneLeLam
  have hOneLeRho : (1 : ℝ) ≤ L.ρ := hundred_le_lam.trans (Nat.le_ceil _)
  have hRhoLeScaled : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.additionLawsExistIff.nonneg
  have ten_pow_eight_le_T := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [LiftParameters.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans hOneLeLam) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans hOneLeLam)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) hOneLeLam, one 3]
  · have hPowThirteenRhoLe : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.depth5 := by exact_mod_cast hFlatRep
    have hPowSixRhoLe : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.depth5 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         hOneLeU (by norm_num)) (by positivity)).trans hPowThirteenRhoLe
    have hOneLeWidth : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
    have hCoeffMulWidthCubeNonneg : 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 := by positivity
    have hJLeTop : L.J ≤ L.top := by
      rw [LiftParameters.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le hOneLeU (one_le_pow₀ hOneLeLam))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.depth5 : ℝ) ^ 2 by
        linarith [le_self_pow₀ hOneLeWidth two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowSixRhoLe c0) (by positivity))).trans_eq (by ring)
    have t₂ : boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.depth5 : ℝ)    ^ 3)) := by
      rw [boxErrorTerm]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left hPowThirteenRhoLe
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hPowThirteenRhoLe 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have levelBounds3 : 12 * L.S.Db ≤ L.S.levelBounds3 := by
      have hHeightNonneg : 0 ≤ L.S.Db := le_trans (by positivity) Db
      rw [IntervalDimensionModel.levelBounds3, le_div_iff₀ L.S.inv_sq_pos, IntervalDimensionModel.sizeLogCost]
      linarith [mul_le_of_le_one_right hHeightNonneg hHeightCondition, show 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w hCoeffMulWidthCubeNonneg (show 0 < 60 by norm_num), w hCoeffMulWidthCubeNonneg (show 26 < 60 by norm_num),
        w ten_pow_eight_le_T (show 0 < 50 by norm_num),
      w ten_pow_eight_le_T (show 6 < 50 by norm_num), w ten_pow_eight_le_T (show 26 < 50 by norm_num),
          w ten_pow_eight_le_T (show 32 < 50 by norm_num)]
  · rw [boxErrorTerm]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) hOneLeRho)))
end TransferBound
open TransferBound

theorem transfer_bound_step : transferBoundStep := by
  intro primeDensityFilter house move hBoxOfIntervalBounds metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c hCoordFamily width_params_exist hCLeU
    hLocalNames obj rep of_affine_compatible hY hCardLeUPow ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, CutParameterBounds.CutParameters L K k := ⟨_, _, CutParameterBounds.parameter_estimates2 hN⟩
  obtain ⟨hFlatRep, Db, hDegree18, -⟩ := LiftParameterBounds.parameter_estimates2 hN
  obtain ⟨space, root, one, total, hSpaceProperty⟩ := parameter_estimates2 hN
  obtain ⟨𝒬, hQProperty, many⟩ := hN.aux
  have M := primeDensityFilter L.S
  obtain ⟨h0, -, hT, -, -, -, -, hHeightBound⟩ := un.height
  obtain ⟨-, -, -, x1, hRange23⟩ := un.range
  have hExcept := un.levelBounds3.2.2.1
  have hNCond := hN.piBound2.1
  have hRangeProperty := un.hPointwiseEstimate4.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.sizes2.1
  have hCEpsLe : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCLeU) (by linarith)
  have hCMuLe : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCLeU) (by linarith)
  have hBoxEstimate : L.S.StructuralData Z (95 * L.π) := fun P hP =>
      ((hBoxOfIntervalBounds Z _ L.x hCoordFamily).1 L.S width_params_exist.hundred_le_lam P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left width_params_exist.card))
      zero_le_two) (Real.exp_pos _).le).trans un.piBound2).trans (by linarith))⟩
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.defect_translate _ 0, A.D_smul_translate, NNReal.coe_natCast]
  have hDSmul : ∀ a : finiteRenamingGroup, A.D (a • y) = A.D y := fun a => A.D_modularAction a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      logWeightedSumBound f ((L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.CoordPolynomial, u = fun α => if ∃ β, bot β = α then (t i : A.CoordPolynomial) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.CoordPolynomial) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.IsFrameApproximationAtPrime P Z (scaleRows u w) (orderIndicator o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.IsFrameApproximationAtPrime P Z (addRowsWithCoefficients top bot (fun _ => N) (scaleRows u w)) (orderIndicator o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP width_params_exist.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := of_affine_compatible (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hCoordFamily.1 o₁ o₂
      rw [hu, ← scale_rows_comm_combine hLocalNames.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP width_params_exist.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (scaleRows u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ width_params_exist.order
      (le_of_add_le_left width_params_exist.sum) hLocalNames obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : finiteRenamingGroup), (N : ℝ) ≤ Real.exp Y →
        L.S.IsWittRepresentation Z (addRowsWithCoefficients top bot (fun _ => (N : A.CoordPolynomial)) (scaleRows u w))
        (orderIndicator o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.eval2 N))
            ((A.bracket2 q).centeredLift ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hNCondition, hNBound⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have hMetricBound := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ hBoxEstimate
        ⟨hNCondition.1, hNCondition.2.1.mono hFlatRep, hNCondition.2.2.trans Db⟩
        ⟨(obj.1.modularAction a).smul _, ((FiltrationApproximation.isIntegerStep_actOn obj.2.1 a).smul _).mono hFlatRep, by
          rw [scale, hDSmul]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans Db⟩ hNBound
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at hMetricBound
      refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans ((Filtration2.dist_centerByFirstMoment_le hm _ _).trans ?_)
      rw [MetricCone.dist_smul_smul, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← MetricCone.dist_smul_smul, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine hMetricBound.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.additionLawsExistIff.saturated_of_lift_base.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small hQCondition => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => hDSmul _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show addRowsWithCoefficients top bot (fun _ => ((0 : ℕ) : A.CoordPolynomial)) (scaleRows u w) =
            scaleRows u w by
          funext α l; simp [addRowsWithCoefficients]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans hQCondition)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.CoordPolynomial)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f hBounds19 controlled_approx_of_same_point using steps
  have hUSixPos : 0 < L.U ^ 6 := pow_pos (by have := hN.sizes2.1; omega) 6
  have hObjSmul := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.additionLawsExistIff.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos hUSixPos (by have := un.weight.2.2.2; omega)) hObjSmul obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ hUSixPos))).1
  have d1 := A.one_le_dim2
  obtain ⟨q, hq, small⟩ := exists_prime_small_weight (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.mapVector q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hBounds19 i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have ten_pow_eight_le_T := h0.trans hT
        linarith [A.D_nonneg (hObjSmul.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast hCardLeUPow)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + boxErrorTerm L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasSum_log_mul_padicValInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hDegree18 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hBounds19 i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (hQProperty q hq).1, (hQProperty q hq).2, is_coprime_of_padic_val_norm_lt_one sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    controlled_approx_of_same_point i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (hBounds19 i).1 q)
                                                   (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.bracket2 q).b ((m : ℝ≥0) • y') ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) - pairing2 ((m : ℝ≥0) • y).centerByFirstMoment
      ((m : ℝ≥0) • y').centerByFirstMoment ≤ _ :=
    L.S.additionLawsExistIff.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 hUSixPos
  rw [← Filtration2.translate_zero ((m : ℝ≥0) • y'), (A.bracket2 q).busemann_smul_shift, Filtration2.translate_zero, Filtration2.centerByFirstMoment_smul,
      Filtration2.centerByFirstMoment_smul, inner_smul_smul, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : norm2 y'.centerByFirstMoment ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normOf_nonneg _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace IntegralRepresentation

theorem dist_nu_nat_smul_le {A : LocalExpansionData} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • x)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans ?_
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_centerByFirstMoment_le (A.bracket2 q).mass_eq_one x y) (Nat.cast_nonneg m)

theorem dist_inv_smul_eq {A : LocalExpansionData} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_smul_le_of_dist_smul_le {A : LocalExpansionData} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hKOne2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_smul_eq (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hKOne2 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem combined_span_mono {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.invLogPow 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.one_le_Q_pow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.hCardBound4.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hK.hCardBound4.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hKProp := hK.hCardBound4.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end IntegralRepresentation

open IntegralRepresentation in
theorem integral_representation_reduction : primeSelectionInputReduction := by
  intro hSlopeInput hLogHouseBounds hFirstConseq hStageInput hStageReduction hSecondConseq hIntermediateStep A n K hK σ _ _ _ Z z α γ a y hc
    hSizeIneq hcard hNonzero hAddBound8 hGapLe hNodes2 hrp hIL
  have hM := hSlopeInput K.S
  have hStageSigma := (hStageInput K).1 σ
  have hReduced := (hStageReduction K hK).2 Z z hc hcard
  have hL := hFirstConseq K hK Z (K.indexedBlockRow σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hLogBound, -, -⟩ := hLogHouseBounds (F := A.F) 0 0
  have hKOne2 : 1 ≤ K.k := le_trans (hK.one_le_Q_pow 122) hK.nodes.1
  have hTwoLeK : 2 ≤ K.k := by
    have := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hKPos : (0 : ℝ) < K.k := by exact_mod_cast hKOne2
  have he1 : 1 ≤ K.invLogPow 60 := hK.one_le_invLogPow le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.piBound2.1.le (hK.one_le_lam_pow 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have hSTenPi : K.S.StructuralData Z ((10 : ℕ) * K.π) := hReduced.1 hSizeIneq 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hNNeg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hNInj : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNAbsLe : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hNExpBound : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.hXAux := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNAbsLe v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp K.hXAux * Real.exp (z γ + K.hXAux) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.hXAux) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hGapLe
  choose g hg using fun v => hReduced.2.1 α γ (N v) hNonzero (hNExpBound v)
  obtain ⟨C, hCSpec, hCBound⟩ := hIntermediateStep K hK Z (K.indexedBlockRow σ) (K.indexedBlockRow σ) α γ a y N g
    (fun v => hSumEstimate4 (addCoordinateMultiple α γ (N v))) hloc hNonzero hIL hNInj hNAbsLe hNodes2 hrp hStageSigma.frame
    fun v => ⟨le_trans (hg v) hπ, hStageSigma.add α γ (N v) hNonzero hAddBound8⟩
  obtain ⟨G, hGSpec, hGBound⟩ := K.S.additionLawsExistIff.saturated_of_lift_base.step C hTwoLeK hNNeg
  rw [hCSpec] at hGSpec
  have hRhoZeroGeOne : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.hCardBound4.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hK.hCardBound4.1)
    exact_mod_cast this
  have hRatioPos : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hMPrime := hM.of_prime hGSpec hRatioPos
  have hX :
      2 * (K.k * A.D y + boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hKDegBound := hK.D_pos2
    have h1 : K.k * A.D y + boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hNodes2.2.2 hKPos.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have hKRhoLe : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have hQPowBound : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.hundred_mul_pow_le_pow (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.levelBounds3.2.2
      have hη := hK.eta_le_one
      have hμ := hK.mu_nonneg
      have hRhoDNonneg : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at hQPowBound
      nlinarith [mul_le_mul_of_nonneg_right hKRhoLe hKDegBound.le]
    rw [div_le_iff₀ hRatioPos, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hOneLeK : (1 : ℝ) ≤ K.k := by exact_mod_cast hKOne2
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.mu_nonneg hOneLeK
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hMPrime hX fun P _ hP m hm hPm => ?_
  have hPOneLt : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have hMLogNonneg : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hPOneLt.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hPowExpBound : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := hReduced.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNonzero hPowExpBound
  refine ⟨g', hg', ?_⟩
  have hy : K.WittRepresentable Z (K.indexedBlockRow σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.invLogPow 60) 100 1 :=
    hL.hCardBound4 a y (K.invLogPow 60) 100 hNodes2 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.CoordPolynomial) ≠ (N v : A.CoordPolynomial) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hNNeg v]
  have hZeroHeight : logHouse (0 : A.CoordPolynomial) ≤ 3 * K.J := by
    have := hLogBound 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.j_pos]
  have h0 := hCBound 0 hZeroHeight (by simpa using hsN 0 le_rfl)
  have hTrivialEq :
      addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.CoordPolynomial)) (K.indexedBlockRow σ) = K.indexedBlockRow σ := by
    funext β l
    simp [addRowsWithCoefficients]
  rw [hTrivialEq] at h0
  have d0 := hSecondConseq K hK Z _ _ _ _ _ _ _ 100 99 1 2 hSTenPi hy h0 (by norm_num) (by norm_num) hcc
  have hDistBound : dist y ((K.k : ℝ≥0)⁻¹ • C.eval2 0) ≤ 4 * K.invLogPow 60 := by
    refine dist_inv_smul_le_of_dist_smul_le hKOne2 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hPowHeight : logHouse (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoordPolynomial) ≤ 3 * K.J := by
    have := hLogBound _ _ hMLogNonneg hu.le
    linarith [hK.j_pos]
  have hU := hCBound _ hPowHeight (hsN _ (by positivity))
  have hgy := hL.carry Z (hSumEstimate4 (addCoordinateMultiple α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (hStageSigma.add α γ _ hNonzero hAddBound8) hy
  have d1 := hSecondConseq K hK Z _ _ _ _ _ _ _ 99 99 1 2 hSTenPi hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toEquivariantModel.actOn_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.eval2 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoordPolynomial)) ≤ 4 * K.invLogPow 60 := by
    refine dist_inv_smul_le_of_dist_smul_le hKOne2 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hActionComm : g' • (A.bracket2 P.1).centeredLift ((m : ℝ≥0) • y) = (A.bracket2 P.1).centeredLift ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeData_actOn P.1 g' ((m : ℝ≥0) • y) 0 IntegrableChain.o).1]
    exact congrArg _ (A.toEquivariantModel.actOn_smul g' _ y)
  have hGPBound := (hGBound P.1 m).trans (combined_span_mono hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoordPolynomial) = ((P.1 : ℕ) : A.CoordPolynomial) ^ m := by push_cast; rfl
  have e1 := (dist_nu_nat_smul_le P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have hMulBound := (dist_nu_nat_smul_le P.1 m y _).trans (mul_le_mul_of_nonneg_left hDistBound (Nat.cast_nonneg m))
  rw [dist_comm] at hMulBound hGPBound
  rw [hcast] at e1
  have hScaledBound := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hMInvLogNonneg : 0 ≤ (m : ℝ) * K.invLogPow 60 := mul_nonneg (Nat.cast_nonneg m) (hK.errorBound_pos 60).le
  rw [hActionComm]
  calc _ ≤ _ := dist_triangle4 _
        ((A.bracket2 P.1).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.eval2 (((P.1 : ℕ) : A.CoordPolynomial) ^ m)))
        ((A.bracket2 P.1).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.eval2 0)) _
    _ ≤ m * (4 * K.invLogPow 60) + m * K.invLogPow 60 + m * (4 * K.invLogPow 60) := add_le_add (add_le_add e1 hGPBound) hMulBound
    _ ≤ m * K.invLogPow 59 := by linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
