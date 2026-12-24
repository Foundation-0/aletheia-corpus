/- Reading edition
Shows that shifting the argument by a small integer function of an independent local
variable changes the shifted family value only slightly, first via an entropy bound and
then by the first low digit sum.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
import P.ZeroEstimates.V.VanishingWeightShiftStability
import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
import P.Zeta.P.PartitionElementBracketCalculus
import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ShiftEstimates2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

private theorem shift_dist_le_entropy_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (integerShift : Δ → ℤ) {τ₀ : ℝ} (hSmallTermBound : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(integerShift c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (hGammaLe10 : ϱ ≤ 1) (hBoundRho : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (shift2 X (integerShift ∘ Z)) ⊞₂ ϱ • partitionValue w.A.toEquivariantModel Z) (J.Y X ⊞₂ ϱ • partitionValue w.A.toEquivariantModel Z) ≤
      50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : Uniform2 (shift2 X (integerShift ∘ Z)) :=
    (Indep.shearMatrix hX hXZ fun c => Equiv.addRight ((integerShift c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tauPos
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tauBound2]
  have hSqrtTermNonneg : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := Setup2.VanishingWeights.norm_le_of_boundedBy w J hX'
    have hn₂ := Setup2.VanishingWeights.norm_le_of_boundedBy w J hX
    have hd : dist (J.Y (shift2 X (integerShift ∘ Z)) ⊞₂ ϱ • partitionValue w.A.toEquivariantModel Z) (J.Y X ⊞₂ ϱ • partitionValue w.A.toEquivariantModel Z) ≤
        4 * √sc.T := by
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm2 _ + norm2 _ ≤ _
      linarith
    have hEntropyArgLeOne : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have hEntropyBound5 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) hEntropyArgLeOne
    have hs : √(sc.T / 4) ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [hEntropyBound5, hε, hT])
    have hSqrtQuarterEqHalf : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have hMostPrimesDist : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ w.A.restrictValue P (ϱ • partitionValue w.A.toEquivariantModel Z))
        (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (ϱ • partitionValue w.A.toEquivariantModel Z)) ≤
          2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E, hEigenShift, hShiftApprox, hE, hApproxBound⟩ := exists_indep_approximate_shift_reduction hX hXZ integerShift hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', hEApprox⟩ := exists_nondegenerate_mod_approx2 (m := ((P : ℕ) ^ sc.n)) hX'
    have hPrimePowDivQLeTauTenth : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQPos]; push_cast
      have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLeYPow, J.hat]
    have hTauZeroMulQDivQ : τ₀ * q / q = τ₀ := by field_simp
    rw [hTauZeroMulQDivQ] at hApproxBound
    have hShiftedENondeg : Uniform2 (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.shearMatrix hEigenShift hShiftApprox fun c => Equiv.addRight ((integerShift c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨hEApprox.1, by linarith [hEApprox.2]⟩
    have d₂ := h₂ E ⟨hEigenShift, by linarith⟩
    have hcone : w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        ϱ • partitionValue (w.A.res P) Z = w.cone2 P sc.n a E ⊞₂ ϱ • partitionValue (w.A.res P) Z := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_partitionElement hDataZ, ← (w.core P).pushforward_smul, ← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun c => ((integerShift c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := ϱ) (fun μ _ => hBoundRho μ) hEigenShift hShiftApprox
      exact this
    have hp : prob (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := FiniteProbability.prob_nonneg (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (integerShift ∘ Z))) ω)
      have : prob (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          prob (fun ω => E'' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (integerShift ∘ Z))) ω) +
            prob (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (integerShift ∘ Z))) ω) :=
        FiniteProbability.event_measure_le_add_of_imp_or (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hEApprox.2]
    have hLogCardZModLeT : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPLeY
      have hNCastNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.depthBound2, mul_le_mul_of_nonneg_left hLogPLeLogY hNCastNonneg]
    have hLogCardZModNonneg : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (prob fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (prob fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_fano_const (FiniteProbability.loc_comp_binary hEApprox.1.1 hShiftedENondeg.1 (fun a b => a - b)) 0
    have hp0 := FiniteProbability.prob_nonneg (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have hEntropyBound5 : Real.binEntropy (prob fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp hLogCardZModLeT hLogCardZModNonneg (by linarith)
    have hConeDistBound : dist (w.cone2 P sc.n a E'') (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [(w.core P).isometry_pushforward.dist_eq]
      refine le_trans (ZeroEstimates.Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) J.toBoundedStep (ϱ := ϱ) (fun μ _ => hBoundRho μ) hEApprox.1 hShiftedENondeg) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have hRhoLe9 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast hGammaLe10
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have hRhoNonneg : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold entropyScale
      nlinarith
    rw [w.A.reduce_smul, reduce_partitionElement P hDataZ]
    calc dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ ϱ • partitionValue (w.A.res P) Z) (w.A.restrictValue P (J.Y X) ⊞₂ ϱ • partitionValue (w.A.res P) Z)
        ≤ dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ ϱ • partitionValue (w.A.res P) Z) (w.cone2 P sc.n a E'' ⊞₂ ϱ • partitionValue (w.A.res P) Z) +
          dist (w.cone2 P sc.n a E'' ⊞₂ ϱ • partitionValue (w.A.res P) Z)
            (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • partitionValue (w.A.res P) Z) +
          dist (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • partitionValue (w.A.res P) Z)
            (w.A.restrictValue P (J.Y X) ⊞₂ ϱ • partitionValue (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add hConeDistBound le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have hF0 : (partitionValue w.A.toEquivariantModel Z).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hDataZ hsq he he1 (by rw [hSqrtSq]; exact hH)
  rw [hSqrtSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have hRhoLe9 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast hGammaLe10
  have hSmulMono := Setup2.PathApproximation.mono w (Setup2.PathApproximation.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) hRhoLe9)
    (mul_le_of_le_one_left (by positivity) hRhoLe9) (mul_le_of_le_one_left he.le hRhoLe9)
  have hSmulFirstMomentZero : (ϱ • partitionValue w.A.toEquivariantModel Z).mean2 = 0 := by rw [Filtration2.degree_smul, hF0, mul_zero]
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hX') (J.approx X hX) hSmulFirstMomentZero hSmulMono
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hMostPrimesDist
  linarith

private theorem entropy_error_le_of_le_four_div_pow {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    entropyScale x T ≤ 4 / (T * √T) := by
  have hTPos4 : 0 < T := by linarith
  have hTPowLe11 : 0 < T ^ 4 := pow_pos hTPos4 4
  have hTCubePos : 0 < T ^ 3 := pow_pos hTPos4 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one hTPowLe11]; norm_num at h; linarith)
  have hb := binEntropy_le_three_mul_rpow h0 hx1
  have hXThreeQuartersLe : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) hTPowLe11.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul hTPos4.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have hFourthPowLt := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at hFourthPowLt
      norm_num at hFourthPowLt
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 hTCubePos.le)
  have hXMulTLe : x * T ≤ 4 / T ^ 3 := by
    have hTNeZero : T ≠ 0 := hTPos4.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx hTPos4.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hTPos4.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hTCubePos.le
    nlinarith
  unfold entropyScale
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg hTPos4.le (Real.sqrt_nonneg _)))

theorem local_shift_dist_le_lowDigitSum (hT : isAdmissible2 sc) {Q : ℕ} [NeZero Q] (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q a) {θ : ℝ≥0} (haLeTheta : ∀ m μ, a m μ ≤ θ) {A : SampleDomain → ZMod Q}
    (hA : Uniform2 A) {Δ : Type} [Fintype Δ] {β : SampleDomain → Δ} (hβ : Loc β) (hIndep55 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (shift2 A (κ ∘ β)) ⊞₂ θ • partitionValue w.A.toEquivariantModel β) (J.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel β) ≤
      lowDigitSum sc 1 := by
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hTrillionLeT : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, hsEqSixthRoot⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsEqSixthRoot]; exact Real.rpow_nonneg hTPos4.le _
  have hsSixthEqT : s ^ 6 = sc.T := by
    rw [hsEqSixthRoot, ← Real.rpow_mul_natCast hTPos4.le]
    norm_num
  have hHundredLeS : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [hsSixthEqT] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have hsPos : 0 < s := by linarith
  have hSqrtTEqSCube : √sc.T = s ^ 3 := by
    rw [← hsSixthEqT, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hLowDigitSumEqInvSSq : lowDigitSum sc 1 = (s ^ 2)⁻¹ := by
    unfold lowDigitSum
    rw [pow_one, Real.rpow_neg hTPos4.le]
    congr 1
    rw [hsEqSixthRoot, ← Real.rpow_mul_natCast hTPos4.le]
    norm_num
  have hELeInvSNinth : sc.e ≤ (s ^ 9)⁻¹ := by
    have hTNegTwentyEqInvSPow : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg hTPos4.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hsSixthEqT, ← pow_mul]
    have h := hT.2.2
    rw [hTNegTwentyEqInvSPow] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, hTau0Def⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have hTPowLe11 : 0 < sc.T ^ 4 := pow_pos hTPos4 4
  have hTauZeroNonneg : 0 ≤ τ₀ := by rw [hTau0Def]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [hTau0Def, one_div, ← div_eq_inv_mul, le_div_iff₀ hTPowLe11]
    linarith
  have hSmallTermBound : τ₀ ≤ 1 / 4 := by
    rw [hTau0Def]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeT 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.tauBound2
    have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one hTPos4]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) hTPowLe11.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [hTau0Def]
    linarith
  have hf := entropy_error_le_of_le_four_div_pow hHundredLeT (by linarith [sc.tauPos]) hx
  have hEntropySumLeInvSNinth : 50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [hSqrtTEqSCube, ← hsSixthEqT, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have hHBetaLeT : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := hHBetaLeT.trans sc.threshold_le_half
  have hA' : Uniform2 (shift2 A (κ ∘ β)) := (Indep.shearMatrix hA hIndep55 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 hsPos
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hHundredLeS
  rw [hLowDigitSumEqInvSSq]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := shift_dist_le_entropy_bound J hA hβ hIndep55 hHG κ hSmallTermBound hκ' hθ (fun μ => haLeTheta 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := Setup2.VanishingWeights.dist_shift_box_le_with_entropy w J hA hβ hIndep55 hHG κ hSmallTermBound hκ'
    have hn : |norm2 (J.Y (shift2 A (κ ∘ β))) ^ 2 - norm2 (J.Y A) ^ 2| ≤ 0 := by
      rw [show norm2 (J.Y (shift2 A (κ ∘ β))) = norm2 (J.Y A) from ZetaTheory.TransferCertificate.normFromZero_eq_of_nondegenerate J.toRationalApproximantFamily.toStructuralData _ _ hA' hA]
      simp
    have hr := ZetaTheory.SelectedCoordinatePairs.dist_add_smul_partition_sq_le w.A.toEquivariantModel hβ hA.1 hIndep55 (J.mean _ hA') (J.mean _ hA)
      (polar_of_mean_zero_of_dimensionProduct w.A.prod (J.mean _ hA)) (J.fix _ hA) hHBetaLeT (Setup2.VanishingWeights.norm_le_of_boundedBy w J hA')
      (Setup2.VanishingWeights.norm_le_of_boundedBy w J hA) h1 hn hθ.le
    rw [hSqrtTEqSCube] at hr
    have hEntropySumNonneg : 0 ≤ 50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold entropyScale
      linarith
    have h3 : 4 * (50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right hEntropySumLeInvSNinth (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (shift2 A (κ ∘ β)) ⊞₂ θ • partitionValue w.A.toEquivariantModel β) (J.Y A ⊞₂ θ • partitionValue w.A.toEquivariantModel β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end ZetaTheory.PrimePowerApproximation.ShiftEstimates2
