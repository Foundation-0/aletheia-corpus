/- Reading edition
Bounds the distance between partition-boxed lifts when inputs agree with a local shift
outside probability τ0, using an entropy error. Shows that triply shifted boxed lifts
differ by at most 2/T.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.C.ConeDistanceAndToleranceTransfer
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.M.ModularDigitCarryEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.DigitLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_box_partition_le_entropy {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.VanishingWeights sc m₁ a) (J' : w.VanishingWeights sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : SampleDomain → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : SampleDomain → ZMod m₂} (hX' : Uniform2 X') (hIndepXPrimeC : Indep X' c) (κ : Δ → ℤ) {X : SampleDomain → ZMod m₁} (hX : Uniform2 X)
    {τ₀ : ℝ} (hSmallTermBound : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : prob (fun o => lift2 X o ≠ κ (c o) + lift2 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel c) (J'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel c) ≤
      22 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tauPos
  have hTauZeroNonneg : 0 ≤ τ₀ := le_trans (FiniteProbability.prob_nonneg _) hpr
  have hMOnePos : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have hMTwoPos : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have hDistEventually : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c))
        (w.A.restrictValue P (J'.Y X') ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c)) ≤
          2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names X' hX'
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnLogPLeT : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPLeY) (Nat.cast_nonneg _)).trans sc.depthBound2
    have hPPowLeYPow : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) hPLeY _
    have hPPowDivMOneLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hMOnePos]
      linarith only [hPPowLeYPow, J.hat]
    have hPPowDivMTwoLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hMTwoPos]
      linarith only [hPPowLeYPow, J'.hat]
    obtain ⟨E', hShiftNondeg, hIndep, hEPos, -⟩ := exists_indep_approximate_shift_reduction hX' hIndepXPrimeC (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', hEDoublePrimeSpec⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, hESpec⟩ : ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hENondeg : Uniform2 E := by
      rw [hESpec]
      exact (Indep.shearMatrix hShiftNondeg hIndep fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have hELiftMismatchLe : prob (fun ω => E ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => E' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X') ω)
        (C := fun ω => lift2 X ω ≠ κ (c ω) + lift2 X' ω)
        (A := fun ω => E ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [project2] at hB ⊢
        rw [hESpec]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have hEDoublePrimeMismatchLe : prob (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := IsApproximateReduction.disagreement_le_add2 hEDoublePrimeSpec (⟨hENondeg, hELiftMismatchLe⟩ : IsApproximateReduction (sc.τ / 10 + τ₀) E (lift2 X))
      linarith
    have d₁ := h₁ E'' ⟨hEDoublePrimeSpec.1, by linarith [hEDoublePrimeSpec.2]⟩
    have d₂ := h₂ E' ⟨hShiftNondeg, by linarith⟩
    have hStepEstimate := w.dist_cone_le_of_prob_ne P J.toBoundedStep J.le_one hEDoublePrimeSpec.1 hENondeg hEDoublePrimeMismatchLe hSmallTermBound hnLogPLeT
    have hcone : w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c = w.cone2 P sc.n a E' ⊞₂ partitionValue (w.A.res P) c := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_partitionElement hc, ← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      rw [hESpec]
      have := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hShiftNondeg hIndep
      simpa only [one_smul] using this
    rw [reduce_partitionElement P hc]
    have t₁ : dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) ≤
        4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add hStepEstimate le_rfl
    have t₃ : dist (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) c)
      (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c)
    linarith
  have hH : H c ≤ sc.G := by
    have h1 := entropy_le_log_card hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.hundred_le_T]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.threshold_le_half]
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hF0 : (partitionValue w.A.toEquivariantModel c).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hc hsq he he1 (by rw [hSqrtSq]; exact hH)
  rw [hSqrtSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDistEventually
  linarith

theorem dist_box_triple_shift_le (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (hLogQLe7 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : isAdmissible2 sc) (ballData : w.VanishingWeights sc Q a) (hVanishingPrime : w.VanishingWeights sc Q' a) {W : SampleDomain → ZMod Q'}
    {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q} (hTripleNondeg2 : Uniform2 fun o => (W o, (B o, X o))) :
    dist (hVanishingPrime.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ partitionValue w.A.toEquivariantModel W)
      (ballData.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ partitionValue w.A.toEquivariantModel W) ≤ 2 / sc.T := by
  classical
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQPrimePos : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have hOneLeTTenth : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have hqLeQ : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) hOneLeTTenth).trans hQ
    exact_mod_cast this
  have hQLeQPrime : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) hOneLeTTenth).trans hQ'
    exact_mod_cast this
  have hp : Uniform2 (pair2 W (fun o => (B o, X o))) := hTripleNondeg2
  obtain ⟨hWNondeg, hBXNondeg, hIndepW⟩ := nondegenerate_pair_iff.1 hp
  have hp₂ : Uniform2 (pair2 B X) := hBXNondeg
  obtain ⟨hBNondeg, -, hIndepBX⟩ := nondegenerate_pair_iff.1 hp₂
  have hBAddXNondeg : Uniform2 fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.shearMatrix hBNondeg hIndepBX fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have hWAddXAddBNondeg : Uniform2 fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.shearMatrix hWNondeg hIndepW fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono hIndepW (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log hQPrimePos).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (hLogQLe7.trans h1)
  have hpr : prob (fun o => lift2 (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + lift2 (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := FrameShift.prob_le_val_add_le hBNondeg q
    have h₂ := FrameShift.prob_le_val_add_le hWNondeg Q
    refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [lift2]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hHundredLeT
  have hrMulT : r * sc.T = 1 := by rw [hr]; field_simp
  have hInvTPowEqRPow : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have hqDivQLeRPowTen : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← hInvTPowEqRPow, div_le_iff₀ hQPos]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have hQDivQPrimeLeRPowTen : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← hInvTPowEqRPow, div_le_iff₀ hQPrimePos]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have hPowTenLeEight : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have hPowEightLe : r ^ 8 ≤ r ^ 2 / 6 := by
    have hRPowSixLeR : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.power_bound
  have hEDivTLeRSq : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have hTauLeRPowEight : sc.τ ≤ r ^ 8 := by
    have h1 := sc.tauBound2
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) hEDivTLeRSq 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have hTauPos : 0 < sc.τ := sc.tauPos
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hXLeSixRPowEight : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have hXMulTLeSqrt : x * sc.T ≤ √x := by
    have hSqrtXNonneg := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx hTPos.le) hSqrtXNonneg
      _ = √x := by rw [hrMulT, mul_one]
  have hf := entropy_error_le hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) hXMulTLeSqrt
  have hELeRPowTwenty : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, hInvTPowEqRPow] at h
    exact h
  have hELeRSq : sc.e ≤ r ^ 2 := hELeRPowTwenty.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := dist_box_partition_le_entropy hVanishingPrime ballData hWNondeg.1 hcard hBAddXNondeg hVW (fun d : ZMod Q' => (d.val : ℤ)) hWAddXAddBNondeg
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have hTwoDivTEq : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [hTwoDivTEq]
  nlinarith [pow_pos hr0 2]

end ZetaTheory.PrimePowerApproximation.DigitLift
