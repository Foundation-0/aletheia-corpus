/- Reading edition
Bounds distances between lifts of shifted inputs by height and verifies a numeric scale
bound. Shows that stacks of lifted families are asymptotically monotone with constants 8
and L1√|σ|.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.S.ScaleConstantBounds
public import P.Zeta.C.ConeEntropyDistanceBounds
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.ZeroEstimates.C.CombinedApproximantPathBound
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.StackAsympMonotone

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ConeEntropyBounds

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}


theorem dist_eval_le_of_lift_diff_determined (hT : isAdmissible2 sc) {Q : ℕ} [NeZero Q] (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q a) {B B' : SampleDomain → ZMod Q} {Δ : Type} [Fintype Δ] {β : SampleDomain → Δ}
    (κ : Δ → ℤ) (hB : Uniform2 B) (hB' : Uniform2 B') (hβ : Loc β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ))
    (hκ : ∀ o, lift2 B o - lift2 B' o = κ (β o)) : dist (J.Y B) (J.Y B') ≤ 4 * √(H β) + lowDigitSum sc 1 := by
  have he := sc.tPowInvPos
  have he1 := sc.e_le_one_hundredth
  have hTauLower := sc.tauPos
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTauTCubeLe := ScaleConstantBounds.tau_mul_T_cube_le_e_four (sc := sc)
  have hTCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hTauTLeEFourth : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left hTCube hTauLower.le) hTauTCubeLe
  have hEFourthLeOne : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by nlinarith
  have hScaleAux := ScaleConstantBounds.conditionalEntropy_bound_le_two_e (sc := sc)
  have hLargeTBound := ScaleConstantBounds.thousand_T_e_le_level_one hT
  have hScaledELeScaledTE : 1000 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have hEntropyBetaNonneg : 0 ≤ H β := entropy_nonneg β
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction (sc.τ / 10) E (lift2 B) →
      IsApproximateReduction (sc.τ / 10) E' (lift2 B') →
      dist (w.cone2 P sc.n a E) (w.cone2 P sc.n a E') ≤ 4 * √(H β) + 4 * entropyScale (sc.τ / 5) sc.T := by
    intro P hP E E' hE hRenamed
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hNLogPLeT2 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.bounded2 P hP).2) (Nat.cast_nonneg _)).trans sc.depthBound2
    set f : Δ → ZMod ((P : ℕ) ^ sc.n) := fun c => ((κ c : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hf
    have hD : Loc fun o => E o - E' o :=
      (hE.exists_uniform_multiplier_of_lifts.1.pair2 hRenamed.exists_uniform_multiplier_of_lifts.1).comp fun x : ZMod ((P : ℕ) ^ sc.n) × ZMod ((P : ℕ) ^ sc.n) => x.1 - x.2
    have hpr : prob (fun o => E o - E' o ≠ f (β o)) ≤ sc.τ / 5 := by
      refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E o ≠ project2 _ (lift2 B) o)
        (C := fun o => E' o ≠ project2 _ (lift2 B') o) ?_).trans ?_
      · intro o h1 h2 h3
        push_neg at h1 h2
        apply h3
        rw [h1, h2]
        simp only [project2, hf]
        rw [← Int.cast_sub, hκ o]
      · linarith [hE.2, hRenamed.2]
    have hErrorProbNonneg : 0 ≤ prob (fun o => E o - E' o ≠ f (β o)) := Locality.prob_nonneg _
    have hErrorProbLe := entropy_le_of_approx_function hD hβ f
    have hb : Real.binEntropy (prob fun o => E o - E' o ≠ f (β o)) ≤ Real.binEntropy (sc.τ / 5) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hErrorProbNonneg, by linarith⟩ ⟨by positivity, by linarith⟩ hpr
    have hLogTermNonneg3 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (prob fun o => E o - E' o ≠ f (β o)) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤
        sc.τ / 5 * sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]; exact mul_le_mul hpr hNLogPLeT2 hLogTermNonneg3 (by positivity)
    have hErrorSqEq : entropyScale (sc.τ / 5) sc.T ^ 2 = Real.binEntropy (sc.τ / 5) + sc.τ / 5 * sc.T := by
      unfold entropyScale
      have := Real.binEntropy_nonneg (p := sc.τ / 5) (by positivity) (by linarith)
      rw [Real.sq_sqrt (by positivity)]
    have hDiffEntropyBound : H (fun o => E o - E' o) ≤ H β + entropyScale (sc.τ / 5) sc.T ^ 2 := by rw [hErrorSqEq]; linarith
    have hErrorNonneg : 0 ≤ entropyScale (sc.τ / 5) sc.T := Real.sqrt_nonneg _
    have hsq : √(H fun o => E o - E' o) ≤ √(H β) + entropyScale (sc.τ / 5) sc.T := by
      calc √(H fun o => E o - E' o) ≤ √((√(H β) + entropyScale (sc.τ / 5) sc.T) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt hEntropyBetaNonneg, Real.sqrt_nonneg (H β)]
        _ = √(H β) + entropyScale (sc.τ / 5) sc.T := Real.sqrt_sq (by positivity)
    have hm := cone_dist_le_sqrt_entropy_sub (w := w) P J.toBoundedStep J.le_one hE.exists_uniform_multiplier_of_lifts hRenamed.exists_uniform_multiplier_of_lifts
    linarith
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names B hB) (J.names B' hB')
  have hQ : sc.ω.ForMostGoodPrimes (sc.e + sc.e) fun P => dist (w.A.restrictValue P (J.Y B)) (w.A.restrictValue P (J.Y B')) ≤
      2 * sc.e + (4 * √(H β) + 4 * entropyScale (sc.τ / 5) sc.T) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.exists_nondegenerate_approx2 w hB P hP
    obtain ⟨E', hRenamed⟩ := J.exists_nondegenerate_approx2 w hB' P hP
    have d1 := hPQ.1 E (IsApproximateReduction.mono hE (by linarith))
    have d2 := hPQ.2 E' (IsApproximateReduction.mono hRenamed (by linarith))
    rw [dist_comm] at d2
    have := dist_triangle4 (w.A.restrictValue P (J.Y B)) (w.cone2 P sc.n a E) (w.cone2 P sc.n a E')
      (w.A.restrictValue P (J.Y B'))
    linarith [hcone P hP E E' hE hRenamed]
  have := w.dist_le_of_mostPrimes_close sc (J.approx B hB) (J.approx B' hB') (by linarith) hQ
  linarith

theorem twenty_pow_thousandth_le_T (hT : isAdmissible2 sc) : 10 * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T := by
  have hTenPowLeT : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTenPowLeT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hTPos.le _
  have hTEqUPow : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTenLeU : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [hTEqUPow] at hTenPowLeT
    exact (not_le.2 hlt) hTenPowLeT
  have hu3 : u ^ 3 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 10 * u ≤ u ^ 2 := by nlinarith
  have h2 : 100 * u ≤ u ^ 3 := by nlinarith
  rw [hTEqUPow]
  calc 10 * (2 * u) ≤ 100 * u := by linarith
    _ ≤ u ^ 3 := h2
    _ ≤ u ^ 1000 := hu3

set_option maxHeartbeats 800000 in
theorem asympMonotone_stack (hT : isAdmissible2 sc) {σ : Type} [Fintype σ] [DecidableEq σ]
    (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (a α))
    {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    AsympMonotone (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) S 8 (lowDigitSum sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ hTauLower hτ1 hpr
  have hKBoundNonneg : 0 ≤ hKBound6 τ S := Real.sqrt_nonneg _
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hLowDigitSumOneNonneg : 0 ≤ lowDigitSum sc 1 := Real.rpow_nonneg hTPos.le _
  show dist (coneSum Finset.univ fun α => (J α).Y fun o => X o α)
    (coneSum Finset.univ fun α => (J α).Y fun o => X' o α) ≤ lowDigitSum sc 1 * √(Fintype.card σ) + 8 * hKBound6 τ S
  rcases isEmpty_or_nonempty σ with hSigmaEmpty | hSigmaAux6
  · have hYFamilyEq : (fun α => (J α).Y fun o => X o α) = fun α => (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [hYFamilyEq, dist_self]; positivity
  obtain ⟨N, hNEqCard⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← hNEqCard] at hσ ⊢
  have hNPos : 0 < N := hNEqCard ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  have he0 : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hG : 100 ≤ sc.G := hHundredLeT.trans sc.threshold_le_half
  have hScaledRootTLeT : 10 * (2 * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T := twenty_pow_thousandth_le_T hT
  have hRootTNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hNLeT : (N : ℝ) ≤ sc.T := by linarith
  have hTenNLeG : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.threshold_le_half]
  have hScaleSpec := sc.tauPos
  have hTauTCubeLe := ScaleConstantBounds.tau_mul_T_cube_le_e_four (sc := sc)
  have hTCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hTauTLeEFourth : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left hTCube hScaleSpec.le) hTauTCubeLe
  have hEFourthLeOne : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have hTauLeOne : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) hScaleSpec.le
    linarith
  have hTConsequence := ScaleConstantBounds.thousand_T_e_le_level_one hT
  have hLowDigitSumLeOne : lowDigitSum sc 1 ≤ 1 := by
    unfold lowDigitSum; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hNeLeTe : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hNLeT he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have hXNondeg : ∀ α, Uniform2 fun o => X o α := fun α => nondegenerate_component3 (X := fun α o => X o α) hX α
  have hXPrimeNondeg : ∀ α, Uniform2 fun o => X' o α := fun α => nondegenerate_component3 (X := fun α o => X' o α) hX' α
  have hΛ := log_scale_cost_le_lambda hG he0 he1 hN1 hTenNLeG sc.lambdaLe
  obtain ⟨hA, hC⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (hNEqCard ▸ le_rfl) hNPos
    (fun α => (J α).Y fun o => X o α) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hXNondeg α))
    (fun α _ => (J α).approx _ (hXNondeg α)) (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) (hNEqCard ▸ le_rfl) hNPos
    (fun α => (J α).Y fun o => X' o α) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hXPrimeNondeg α))
    (fun α _ => (J α).approx _ (hXPrimeNondeg α)) (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  simp only [one_smul] at hA hC hA' hC'
  have hM := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (hXNondeg α)
  have hM' := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (hXPrimeNondeg α)
  obtain ⟨β, hBetaSpec⟩ : ∃ β : SampleDomain → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [hBetaSpec]
    exact (hX.1.pair2 hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have hSqrtEntropyBound : √(H β) ≤ 2 * hKBound6 τ S := by
    rw [hBetaSpec]; exact sqrt_entropy_mismatch_le_error hX.1 hX'.1 hTauLower hτ1 hpr hS
  have hOmegaBound : sc.ω.ForMostGoodPrimes (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y fun o => X o α))
        (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * hKBound6 τ S + 2 * sc.e) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM hC)
      (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hPowLeTauQ : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [hPowLeTauQ α, hQPos α]
      exact_mod_cast h'
    have hRatioLeTau : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (hQPos α)]; push_cast; nlinarith [hPowLeTauQ α]
    obtain ⟨E, hENondeg, hEClose⟩ := exists_reduction_close (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', hEPrimeNondeg, hEPrimeClose⟩ := exists_reduction_close (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have hEErrorSmall : ∀ α, prob (fun o => E α o ≠ project2 _ (lift2 fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (hEClose α).trans (hRatioLeTau α)
    have hEPrimeErrorSmall : ∀ α, prob (fun o => E' α o ≠ project2 _ (lift2 fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (hEPrimeClose α).trans (hRatioLeTau α)
    have h3 : dist (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y fun o => X o α))
        (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (w.A.restrictValue P ((J α).Y fun o => X o α)) (w.cone2 P sc.n (a α) (E α)) :=
            dist_finset_box_sum_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ =>
            hn α (Finset.mem_univ α) (E α) ⟨nondegenerate_component3 hENondeg α, (hEErrorSmall α).trans (by linarith)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]
    have hDistBound : dist (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y fun o => X' o α))
        (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (w.A.restrictValue P ((J α).Y fun o => X' o α)) (w.cone2 P sc.n (a α) (E' α)) :=
            dist_finset_box_sum_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ =>
            hn' α (Finset.mem_univ α) (E' α) ⟨nondegenerate_component3 hEPrimeNondeg α, (hEPrimeErrorSmall α).trans (by linarith)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have hEqOfReduce : ∀ o, (∀ α, E α o = project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X o α) o) →
        (∀ α, E' α o = project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, hBetaSpec, hf]
      split_ifs with h
      · simp [project2, lift2, h]
      · simp [project2, lift2]
    have hπ : prob (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ prob fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X o α) o ∨ E' α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X' o α) o :=
            FiniteProbability.prob_mono fun o ho => by
              by_contra hcon
              push_neg at hcon
              exact ho (hEqOfReduce o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), prob fun o =>
              E α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X o α) o ∨ E' α o ≠ project2 ((P : ℕ) ^ sc.n) (lift2 fun o => X' o α) o :=
            ZeroEstimates.measure_finset_exists_le_sum _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (FiniteProbability.event_measure_le_add_of_imp_or fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (hEErrorSmall α) (hEPrimeErrorSmall α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (hENondeg.1.pair2 hEPrimeNondeg.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have hErrorProbLe := entropy_le_of_approx_function hD hβ f
    have hErrorProbNonneg := Locality.prob_nonneg fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hNLogPLeT2 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.bounded2 P hP).2) (Nat.cast_nonneg _)).trans sc.depthBound2
    have hLogTermNonneg3 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, hNEqCard]
    have hNTauLeE4 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right hNLeT hScaleSpec.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have hDiffMismatchBound : (prob fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left hNLogPLeT2 (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul hNLeT hNLeT (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have hSplitBound := ScaleConstantBounds.binEntropy_add_le_sq (sc := sc) hErrorProbNonneg (hπ.trans hNTauLeE4) hDiffMismatchBound
    have hEntropyBetaNonneg : 0 ≤ H β := entropy_nonneg β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * hKBound6 τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt hEntropyBetaNonneg, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * hKBound6 τ S + 2 * sc.e := by linarith
    have hPairBound := boxSum_cone_dist_le_sqrt_entropy (w := w) P hSevenLeP (fun α => (J α).toBoundedStep) (fun α => (J α).le_one) hENondeg hEPrimeNondeg
    rw [dist_comm] at hDistBound hc'
    have t1 := dist_triangle4 (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y fun o => X o α))
      (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y fun o => X o α))
      (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α))
      (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y fun o => X o α))
      (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E' α))
      (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y fun o => X' o α))
      (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNEqCard]
  have hAuxBound := ScaleConstantBounds.log_size_bound_sq_le hG he0 he1 hN1 hTenNLeG sc.lambdaLe
  have hMainBound := normalized_error_le_one_tenth hG he0 he1 hN1 hTenNLeG sc.lambdaLe hAuxBound
  have hDoubleSumLe : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_le_of_reductions_close hA hA' (by positivity : (0 : ℝ) < sc.e / 64) hDoubleSumLe hDoubleSumLe hK sc.ω hOmegaBound
    (by rw [hsum]; linarith)
  have hSqrtBound : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hSqrtBound] at key
  have hOneLeSqrtN : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have hLowSumLeMulSqrt : lowDigitSum sc 1 ≤ lowDigitSum sc 1 * √(N : ℝ) := le_mul_of_one_le_right hLowDigitSumOneNonneg hOneLeSqrtN
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith

end ZetaTheory.PrimePowerApproximation.StackAsympMonotone
