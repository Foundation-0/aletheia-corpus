/- Reading edition
Bounds the distance between partition-boxed lifts of two inputs that differ by a local
shift except on probability τ0. The bound is 50e plus an entropy term in τ0+τ.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.C.ConeDistanceAndToleranceTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.PartitionShiftEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2)

theorem dist_box_partition_le_entropy_half {sc : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q' a) {Δ : Type} [Fintype Δ] {c : SampleDomain → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : SampleDomain → ZMod q'} (hX' : Uniform2 X')
    (hIndepXPrimeC : Indep X' c) (κ : Δ → ℤ) {X : SampleDomain → ZMod q} (hX : Uniform2 X) {τ₀ : ℝ} (hSmallTermBound : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : prob (fun o => lift2 X o ≠ κ (c o) + lift2 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel c) (J'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel c) ≤
      50 * sc.e + 4 * entropyScale (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tauPos
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hDistEventually : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c))
        (w.A.restrictValue P (J'.Y X') ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel c)) ≤ 2 * sc.e + 4 * entropyScale (τ₀ + sc.τ) sc.T := by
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
    obtain ⟨E', hShiftNondeg, hIndep, hEPos, -⟩ := exists_indep_approximate_shift_reduction hX' hIndepXPrimeC (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have hRatioLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hqPrimePos]
      push_cast
      have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLeYPow, J'.hat]
    obtain ⟨E, hESpec⟩ : ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hIndepShift := Indep.shearMatrix hShiftNondeg hIndep (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have hENondeg : Uniform2 E := by rw [hESpec]; exact hIndepShift.1
    have hApprox : IsApproximateReduction (sc.τ / 10) E (fun o => κ (c o) + lift2 X' o) := by
      refine ⟨hENondeg, ?_⟩
      refine le_trans (FiniteProbability.prob_mono (A := fun ω => E ω ≠ project2 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + lift2 X' o) ω)
        (B := fun ω => E' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [project2] at hB ⊢
      rw [hESpec]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, hE0Approx⟩ := J.exists_nondegenerate_approx2 w hX P hP
    have hE0ApproxShift : IsApproximateReduction (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + lift2 X' o) := IsApproximateReduction.mono_of_prob_ne hE0Approx hpr
    have hMismatchBound : prob (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (IsApproximateReduction.disagreement_le_add2 hE0ApproxShift hApprox).trans (by linarith)
    have hcf := w.dist_cone_le_of_prob_ne P J.toBoundedStep J.le_one (IsApproximateReduction.exists_uniform_multiplier_of_lifts hE0Approx) hENondeg hMismatchBound hSmallTermBound hnLogPLeT
    have hApproxPrime : IsApproximateReduction sc.τ E' (lift2 X') := ⟨hShiftNondeg, by linarith⟩
    have d₁ := h₁ E₀ (IsApproximateReduction.mono hE0Approx (by linarith))
    have d₂ := h₂ E' hApproxPrime
    have hcone : w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c = w.cone2 P sc.n a E' ⊞₂ partitionValue (w.A.res P) c := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_partitionElement hc, ← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      have hs := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hShiftNondeg hIndep
      simp only [one_smul] at hs
      rw [hESpec]
      exact hs
    rw [reduce_partitionElement P hc]
    calc dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c)
        ≤ dist (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E₀ ⊞₂ partitionValue (w.A.res P) c) +
          dist (w.cone2 P sc.n a E₀ ⊞₂ partitionValue (w.A.res P) c) (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) +
          dist (w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) c) (w.A.restrictValue P (J'.Y X') ⊞₂ partitionValue (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropyScale (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropyScale (τ₀ + sc.τ) sc.T := by ring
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

end ZetaTheory.PrimePowerApproximation.PartitionShiftEntropy
