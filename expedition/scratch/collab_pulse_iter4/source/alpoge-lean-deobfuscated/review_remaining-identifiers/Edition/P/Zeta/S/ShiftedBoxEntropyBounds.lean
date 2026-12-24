/- Reading edition
Bounds how much a shift by a much smaller modulus moves a boxed lift, with an entropy
error. Converts that error into 100/T and applies it to drop one shift inside a box.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.DigitLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_shift_box_le_entropy {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q₁ a₁)
    (J' : w.VanishingWeights sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : SampleDomain → ZMod q₁} {Y' : SampleDomain → ZMod q₂}
    (hXY : Uniform2 (pair2 X Y')) {τ₀ : ℝ} (hSmallTermBound : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (shift2 X (lift2 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  have hX' : Uniform2 (shift2 X (lift2 Y')) :=
    (Indep.shearMatrix hX hIndepXY fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.tauPos
  have hQRealPos : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hq2Pos : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have hTau0Nonneg : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, hQRealPos, hq2Pos, hq]
  have hSqrtTermNonneg : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hDistMost : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
        (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y')) ≤ 4 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₃ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names Y' hY
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
    obtain ⟨E, eHat, hPairNondeg, hE, hIndep2, hsum⟩ := exists_pair_shift_approximation hXY ((P : ℕ) ^ sc.n)
    obtain ⟨hENondeg, hEhatLaw, hEIndep⟩ := nondegenerate_pair_iff.1 hPairNondeg
    obtain ⟨E'', hEApprox⟩ := exists_nondegenerate_mod_approx2 (m := ((P : ℕ) ^ sc.n)) hX'
    have hPowDivQ1Le : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQRealPos]; push_cast; linarith only [hPowLeYPow, J.hat]
    have hPowDivQ2Le : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq2Pos]; push_cast; linarith only [hPowLeYPow, J'.hat]
    have hqRatioLe : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ hQRealPos]; linarith
    have hSumNondeg : Uniform2 (fun ω => E ω + eHat ω) := (Indep.shearMatrix hEhatLaw hEIndep.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨hEApprox.1, by linarith [hEApprox.2]⟩
    have d₂ := h₂ E ⟨hENondeg, by linarith⟩
    have d₃ := h₃ eHat ⟨hEhatLaw, by linarith⟩
    have hcone : w.cone2 P sc.n a₁ (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a₂ eHat =
        w.cone2 P sc.n a₁ E ⊞₂ w.cone2 P sc.n a₂ eHat := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shear_invariant (w.sys P h7) J.toBoundedStep J'.toBoundedStep 0 (fun m μ _ => by simpa using ha m μ) 1 1 hPairNondeg
      simpa using this
    have hp : prob (fun ω => E'' ω - (E ω + eHat ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : prob (fun ω => E'' ω - (E ω + eHat ω) ≠ 0) ≤
          prob (fun ω => E'' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (lift2 Y'))) ω) +
            prob (fun ω => E ω + eHat ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (lift2 Y'))) ω) :=
        FiniteProbability.event_measure_le_add_of_imp_or (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hEApprox.2]
    have hLogCardZModLeT : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPLeY
      have hNCastNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.depthBound2, mul_le_mul_of_nonneg_left hLogPLeLogY hNCastNonneg]
    have hLogCardZModNonneg : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + eHat ω)) ≤
        Real.binEntropy (prob fun ω => E'' ω - (E ω + eHat ω) ≠ 0) +
          (prob fun ω => E'' ω - (E ω + eHat ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_fano_const (FiniteProbability.loc_comp_binary hEApprox.1.1 hSumNondeg.1 (fun a b => a - b)) 0
    have hp0 := FiniteProbability.prob_nonneg (fun ω => E'' ω - (E ω + eHat ω) ≠ 0)
    have hEntropyLe : Real.binEntropy (prob fun ω => E'' ω - (E ω + eHat ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp hLogCardZModLeT hLogCardZModNonneg (by linarith)
    have hConeDist : dist (w.cone2 P sc.n a₁ E'') (w.cone2 P sc.n a₁ (fun ω => E ω + eHat ω)) ≤
        4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [(w.core P).isometry_pushforward.dist_eq]
      refine le_trans (ZeroEstimates.Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) J.toBoundedStep (ϱ := 1) (fun μ _ => J.le_one 0 μ) hEApprox.1 hSumNondeg) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
          (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y'))
        ≤ dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
            (w.cone2 P sc.n a₁ E'' ⊞₂ w.cone2 P sc.n a₂ eHat) +
          dist (w.cone2 P sc.n a₁ E'' ⊞₂ w.cone2 P sc.n a₂ eHat)
            (w.cone2 P sc.n a₁ (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a₂ eHat) +
          dist (w.cone2 P sc.n a₁ (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a₂ eHat)
            (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add hConeDist le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_comm (w.cone2 P sc.n a₁ E), dist_comm (w.cone2 P sc.n a₂ eHat)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have heLeOne : sc.e ≤ 1 := by linarith
  have hGLeDiv : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [heLeOne, hG, he]
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) hDistMost
  linarith

theorem entropy_error_le_hundred_div_T {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (hTauLower : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * entropyScale (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have hTPos : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 hTPos
  have hInvMul : T⁻¹ * T = 1 := inv_mul_cancel₀ hTPos.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have hDivEq : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [hDivEq] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have hInvPowLe : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hInvPowEq : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have hInvPowNonneg : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', hInvPowEq, hInvPowLe, hInvPowNonneg]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, hInvPowLe]
  have hSqrtBound : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have hErrorMulSqLeOne : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [hInvMul, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left hErrorMulSqLeOne hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := entropy_error_le hx0 hu0.le hx12 hx1 hSqrtBound
  linarith

theorem dist_box_drop_shift_le (hALeG : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : isAdmissible2 sc) (hVanishQ : w.VanishingWeights sc Q' a) (hVanishG : w.VanishingWeights sc Q g) {W : SampleDomain → ZMod Q'}
    {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q} (hNondeg20 : Uniform2 fun o => (W o, (B o, X o))) :
    dist (hVanishQ.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ hVanishG.Y B)
      (hVanishQ.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ hVanishG.Y B) ≤ 100 / sc.T := by
  have hTGeHundred : 100 ≤ sc.T := sc.hundred_le_T
  have hp : Uniform2 (pair2 W (pair2 B X)) := hNondeg20
  obtain ⟨hW, hBX, hIndep⟩ := nondegenerate_pair_iff.1 hp
  have hs := Indep.shearMatrix hW hIndep fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : Uniform2 fun o => W o + ((X o).val : ZMod Q') := hs.1
  have hShiftIndep : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    FiniteProbability.indep_of_determined_right (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : Uniform2 (pair2 (fun o => W o + ((X o).val : ZMod Q')) B) :=
    nondegenerate_pair_iff.2 ⟨hA, (nondegenerate_pair_iff.1 hBX).1, hShiftIndep⟩
  have hTPowPos : 0 < sc.T ^ 4 := by positivity
  have hSmallTermBound : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have hTPowGeFour : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hTPowGeFour
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hTLeTPow : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have hProdEq : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [hQNonneg, hTLeTPow, hTGeHundred]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := hProdEq.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := dist_shift_box_le_entropy hVanishQ hVanishG hALeG hAB hSmallTermBound hq
  have hShiftEq : shift2 (fun o => W o + ((X o).val : ZMod Q')) (lift2 B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [shift2, lift2, Int.cast_natCast]
  rw [hShiftEq] at key
  exact key.trans (entropy_error_le_hundred_div_T hTGeHundred sc.tPowInvPos.le sc.power_bound sc.tauPos.le sc.tauBound2)

end ZetaTheory.PrimePowerApproximation.DigitLift
