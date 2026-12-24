/- Reading edition
Shows that modular reduction preserves nondegeneracy and controls disagreement, then
combines shift model approximation with independent extension and scale bounds to
establish rational approximation.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.ImportedChain MetricCone
open ArithmeticCore.Scales (logT constT)

namespace RationalApproximation

theorem prime_power_approx_reduce {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)}
    {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V) :
    Uniform2 (reduce2 p j ∘ E) ∧ prob (fun ω => (reduce2 p j ∘ E) ω ≠ project2 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (balanced_reduce hj), (FiniteProbability.prob_mono fun ω hNe heq => hNe ?_).trans h.2⟩
  simp only [Function.comp_apply, reduce2, project2] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end RationalApproximation

theorem rational_approximation (hPrimeParameterBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds)
    (hIndependentExtension : IndependentExtension) (hShiftLevelApproximation : ShiftLevelApproximation) : RationalApproximation := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs hOneLeK _ hj hQ hV2 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : ArithmeticCore.Scales.ScaleBounds3 s := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_scale_bounds s ok
  obtain ⟨C₁, rfl, hFirstApproxBound⟩ := ArithmeticCore.Scales.exists_rat_partition_sum_approx (C₀ := 10) hA le_rfl 2 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, rfl, hSecondApproxBound⟩ := ArithmeticCore.Scales.exists_rational_projection_approx (n := n) (C₀ := 10) hA le_rfl 3
    (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  have hcop := ArithmeticCore.Scales.eventually_scale_iff.1
    (ArithmeticCore.Scales.wittAdditionPullback (n := n) (C₀ := 10) hA le_rfl 3 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))) s ok
  rw [ArithmeticCore.Scales.eventually_scale_iff] at hFirstApproxBound hSecondApproxBound
  have hUpEqv : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (balanced_reduce hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.one_le_height.trans hL.J) two_ne_zero
  have hLamPowLeJ : s.lam ^ 138 ≤ s.J := (hL.twice_pow_le (by have := K.be_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * constT s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.hundred_mul_lam_mul_t_sq_le_lam_sq, hL.hundred_mul_lam_pow_le_of_lt (show 2 < 3 by omega), hL.one_le_lam_pow 2]
  have hti : s.invLambdaPow 3 ≤ s.invLambdaPow 1 := hL.exceptionRate_antitone (by omega)
  have hScaleAux := hL.exceptionRate_le_one 3
  have key : ∀ V, SizeParams s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n 10 k) →
      ∃ u, IsRat d u (R + s.lam * constT s ^ 2 + 2) (B + s.lam ^ 138) ∧
        ArithmeticCore.Scales.GoodApprox 𝒮 (ς + 2 * s.invLambdaPow 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V hConstantCase2 hV
    rcases isEmpty_or_nonempty (PowerOfTwoConstraints 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, hV2.mono (by nlinarith [mul_nonneg hL.eventually_lam_pos.le (sq_nonneg (constT s))]) (by linarith [hL.one_le_lam_pow 138]),
        ForMostGoodPrimes.mono hper (by linarith [hL.exceptionRate_pos 1]) fun p => isEmptyElim p⟩
    have hSrcLoc := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := hIndependentExtension (T := fun _ : SampleDomain => ()) (FiniteProbability.indep_const_unit hSrcLoc).symm hConstantCase2.1
    set V' := rename2 g V
    have hIndepVZ : Indep V' Z := FiniteProbability.indep_of_determined_left hind fun _ _ e => congrArg Prod.fst e
    have hVLoc : Loc V' := hConstantCase2.1.rename2 g
    have hW : Uniform2 (shift2 (x ∘ Z) V') := nondegenerate_shift_of_indep (hsrc p₀).exists_uniform_multiplier_of_lifts (FiniteProbability.indep_of_determined_left hIndepVZ.symm fun _ _ e => congrArg x e)
    have hQCondition : ArithmeticCore.Scales.Small2 s Q := by
      have hScaleBound := (hScaleBounds hs).2.2.2.2.2.2.2
      have hQPos : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have hLogQLeLogSize : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log hQPos (by exact_mod_cast hQ)
      have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold ArithmeticCore.Scales.Small2
      nlinarith
    obtain ⟨v₁, hv₁, -, hVApprox⟩ := hFirstApproxBound s ok _ v R B hW hQCondition hV2 (by linarith [hL.one_le_lam_pow 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, hWApprox⟩ := hSecondApproxBound s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W (shift2 (x ∘ Z) V')) hVLoc hv₁
      (by linarith) (by linarith [hL.twice_pow_le (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : ArithmeticCore.Scales.GoodApprox 𝒮 (ς + 2 * s.invLambdaPow 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine ForMostGoodPrimes.mono ((hper.conj2 hVApprox).conj2 hWApprox) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨hReducedApprox, hSumEstimate2⟩ := RationalApproximation.prime_power_approx_reduce hj hE
      have hSumBound := hShiftLevelApproximation ((hPrimeParameterBounds hs) p).1 hj (hsrc p) (hY p) hpd V' hIndepVZ
        (fun ω => by have := hV (g.1.symm ω); simp only [V', rename2, Function.comp_apply]; linarith) _ hReducedApprox hSumEstimate2
      have hPartitionSumEq : (𝒮 p).shiftIncrement (b p ⊞₂ s.lambdaNNReal • partitionValue (𝒮 p).W (shift2 (x ∘ Z) V')) =
          (𝒮 p).shiftIncrement (b p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) (shift2 (x ∘ Z) V') := by
        rw [ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_partitionElement _ hW.1]
      rw [hPartitionSumEq] at hp₂
      have hb := dist_box_eq_of_compatible (A.restrictValue p.1 v) (s.lambdaNNReal • partitionValue (A.res p.1) (shift2 (x ∘ Z) V')) ((𝒮 p).shiftIncrement (b p))
        (s.lambdaNNReal • partitionValue (A.res p.1) (shift2 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist_pushforward] at hSumBound
      have := dist_triangle (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (projectedShift2 Z x (b p) s.lambdaNNReal V')) ((𝒮 p).shiftIncrement ((Y p).up n E))
      have := dist_triangle (A.restrictValue p.1 v₁) (A.restrictValue p.1 v ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) (shift2 (x ∘ Z) V'))
        ((𝒮 p).shiftIncrement (b p) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) (shift2 (x ∘ Z) V'))
      change dist _ ((𝒮 p).shiftIncrement (projectedShift2 Z x (b p) s.lambdaNNReal V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).shiftIncrement ((Y p) (reduce2 p.1 j ∘ E))) ≤ _ at hSumBound
      change dist _ ((𝒮 p).shiftIncrement ((Y p) (reduce2 p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.add_lam_pow_le_of_lt (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : rename2 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g hUpEqv hVLoc g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.budget n 10 k) := ⟨by have := s.two_le_budget n 10 k; omega⟩
  have hConstantCase2 := (ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_sizeParams_integerLift (C₀ := 10) n le_rfl)) s ok k 0 hOneLeK
  obtain ⟨u, hu, lift⟩ := key _ hConstantCase2 fun ω => by
    have := ZMod.val_lt (coord2 (s.budget n 10 k) 0 ω)
    rw [lift2, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ hApproximation7 using ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_exists_prime_power_approx s ok hConstantCase2
  have wittAdditionPullback := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.conj2 wittAdditionPullback).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨hReducedApprox, -⟩ := RationalApproximation.prime_power_approx_reduce hj (hApproximation7 p)
  obtain ⟨g, rfl⟩ := conj' hReducedApprox.1 hE.1 fun c => (hReducedApprox.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ hReducedApprox, (fixed_proj_invariant_and_fixed g _).1]
  have := hp.1 _ (hApproximation7 p)
  have := hp.2
  linarith

end ArithmeticCore.E.PreliminaryApproximation
