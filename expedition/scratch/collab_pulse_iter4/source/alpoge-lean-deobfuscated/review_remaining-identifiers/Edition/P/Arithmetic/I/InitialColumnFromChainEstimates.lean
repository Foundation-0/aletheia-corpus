/- Reading edition
Combines numerical error bounds, approximate fixed points, chain shift estimates, rational
approximation, and partition comparisons to establish the initial column.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow residueRatio)

private theorem scale_bounds_of_depth_exp_lower [K : logT] {n a : ℕ} {s : Sc} [Scales.Control (n : ℝ)] (h : ScaleAssumptions n a s)
    (h6 : tOfScale s ^ 6 ≤ firstErrorBound n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ tOfScale s ∧ 0 < firstErrorBound n a s ∧
        tOfScale s * firstErrorBound n a s ≤ 1 ∧ tOfScale s ^ 6 ≤
        firstErrorBound n a s * s.lam ∧
      tau2 n a s * tOfScale s = firstErrorBound n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, hOkAux, hbe, -⟩ := h.ok
  unfold logT.T at hT
  have hm : (n : ℝ) ≤ K.m := Scales.Control.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have hMSuccLeCube : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ tOfScale s := by nlinarith
  have hOneLeT4 : 1 ≤ tOfScale s := by nlinarith
  have hScalarCondition : 0 < tOfScale s := by linarith
  have hinv : (tOfScale s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT4
  have he0 : 0 < firstErrorBound n a s := by unfold firstErrorBound invLogPow; positivity
  have he1 : firstErrorBound n a s ≤ (tOfScale s)⁻¹ := by
    unfold firstErrorBound invLogPow
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : tOfScale s * firstErrorBound n a s ≤ 1 := by
    calc tOfScale s * firstErrorBound n a s ≤ tOfScale s *
        (tOfScale s)⁻¹ := mul_le_mul_of_nonneg_left he1 hScalarCondition.le
      _ = 1 := mul_inv_cancel₀ hScalarCondition.ne'
  have hFirstErrorLeOne : firstErrorBound n a s ≤ 1 := he1.trans hinv
  have hOneLe23 : 1 ≤ s.lam := (one_le_pow₀ hOneLeT4).trans hOkAux
  have hFirstErrorCubeLe : firstErrorBound n a s ^ 3 ≤ firstErrorBound n a s := by
    calc firstErrorBound n a s ^ 3 = firstErrorBound n a s * firstErrorBound n a s ^ 2 := by ring
      _ ≤ firstErrorBound n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le hFirstErrorLeOne) he0.le
      _ = firstErrorBound n a s := mul_one _
  refine ⟨ht, he0, hte, h6.trans (mul_le_mul_of_nonneg_right hFirstErrorCubeLe (by linarith)), ?_, hOneLe23, ?_⟩
  · unfold tau2; field_simp
  · exact (pow_le_pow_right₀ hOneLe23 (by have := K.be_lower_bound; omega)).trans hbe

private theorem initial_column_error_bounds {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
    (hte : t * ε ≤ 1) (h6 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have hOneLeT4 : 1 ≤ t := by nlinarith
  have hScalarCondition : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le hOneLeT4) hte
  have hTLeSixth : t ≤ t ^ 6 := le_self_pow₀ hOneLeT4 (by norm_num)
  have hLamPos8 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) h6)
  have hlt : t ^ 6 ≤ l := h6.trans (by nlinarith)
  have hOneLe23 : 1 ≤ l := hOneLeT4.trans (hTLeSixth.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact hTLeSixth.trans h6) hScalarCondition
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos hScalarCondition he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hLamPos8.le
  have hNMulTauLe : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hTTauLe : t * τ ≤ t * (τ * t) := by nlinarith
  have hRhoTauLe : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ hOneLeT4
  have hTwoLeLTSq : 2 ≤ l * t ^ 2 := by nlinarith
  have hRhoMulLTSqLe : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have hFourTSqLeSixth : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have hLFifthNonneg : 0 ≤ l ^ 5 := by positivity
  have hRhoLFifthLe : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ hLFifthNonneg
  have hTwoLFifthLeSixth : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, hOneLe23⟩
  · nlinarith [pow_le_pow_right₀ hOneLe23 (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ hOneLe23 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ hLamPos8]
    nlinarith

private theorem lambda_div_lower_scale_le_two [logT] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ tOfScale s) :
    ((s.lambdaNNReal / lowerScaleNN (etaOfScale s) s.lambdaNNReal : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : etaOfScale s ≤ 1 := by unfold etaOfScale; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hEtaNonneg : 0 ≤ etaOfScale s := by unfold etaOfScale; positivity
  have hLamCoeEq : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((lowerScaleNN (etaOfScale s) s.lambdaNNReal : ℝ≥0) : ℝ) = s.lam * (1 - etaOfScale s / 4) := by
    rw [lowerScaleNN, hLamCoeEq, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, hLamCoeEq, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem initial_column (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds) (hApproxFixedPoint : ApproximateFixedPoint)
    (hChainBounds : ChainShiftAndLowerBounds) (hShiftLevelExists : ShiftLevelExistence) (hRationalApprox :
        RationalApproximation) (hShiftPartitionBound : ShiftLevelPartitionBound)
    (hShiftLevelLower : ShiftLevelLowerBound) (hDiagonalPartition : DiagonalPartitionIdentity) : InitialColumn := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [levelApproxInvariant, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, h6, -, -, -, hPolyWitness, hScaleAux2⟩ := hScaleBounds hadm
  obtain ⟨ht, he0, hte, hScaleAux, hτ, hOneLe23, hScaleBound⟩ := scale_bounds_of_depth_exp_lower hadm h6
  have hOneLeT4 : 1 ≤ tOfScale s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ hOneLe23).trans hScaleBound
  have hmono : Monotone fun k => (s.budget n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := hPolyWitness k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.budget n 10 k) : (0 : ℝ) ≤ _)]
  have hLamPos8 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(tOfScale s * firstErrorBound n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) hLamPos8
    refine ⟨fun _ _ => 0, fun _ g _ _ => action_zero g, ForMostGoodPrimes.of_forall2 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.zero_of_estimates hA).mono (by positivity) (by positivity), ForMostGoodPrimes.of_forall2
          (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [fixedProj, CompleteCATZeroSpace.proj_eq_self ((globally_fixed_closed_subcone (X :=
        (𝒮 p).W.M.F)).1.closed_convex_nonempty globally_fixed_closed_subcone.2) (fun g => action_zero g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.reduceFiltration p.1 0) ((𝒮 p).pushforward ((fun _ => (0 : (𝒮 p).W.M.F)) (reduce2 p.1 0 ∘ E)))
            = norm2 (A.reduceFiltration p.1 (0 : A.M.F)) := by rw [TowerTransport.pushforward_zero]; rfl
        _ = norm2 (0 : A.M.F) := (reduce_firstMoment_and_norm _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := hApproxFixedPoint T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (SizedIndex.size (k : CoordSlot))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ restrictTo (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.lambdaNNReal / lowerScaleNN (etaOfScale s) s.lambdaNNReal
  have hρ : (ρ : ℝ) ≤ 2 := lambda_div_lower_scale_le_two hOneLe23 hOneLeT4
  obtain ⟨hN2, hNCubeLe, hNFourth, hNLe, hPowAux, hEightLower, hR, hB, hti, -⟩ :=
    initial_column_error_bounds (N := n) ht (Nat.cast_nonneg _) he0 hte hScaleAux hτ hρ
  replace hti : s.invLambdaPow 1 ≤ firstErrorBound n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.budget n 10 (2 * n + 50)
  have hTwoLeSize : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, ShiftModelParameters (restrictTo (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := hPrimeBounds hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨Locality.loc_restrict _, hx ▸ FiniteProbability.nondegenerate_coord (hTwoLeSize i) _,
      (stabilizer_fixed_closed_subcone _).1.smul ρ _ ((hst.fix p).mono
          (SupportedStabilizerProjections.restrict_determinedBy_of_subset (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := hPolyWitness (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.budget n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (hTwoLeSize 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := hTwoLeSize i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ tOfScale s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.logModulusBounds.2.2
  choose Y hY using fun p => hShiftLevelExists s.lambdaNNReal (hsrc p)
  have hSizeStep : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := hPolyWitness (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.budget n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.budget n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.budget n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have hMJPowLeSize : m * s.J ^ 5 ≤ size n s n := by
    have h1 := hPolyWitness (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.budget n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have hDistControl : ForMostGoodPrimes (2 * firstErrorBound n a s) fun p => dist (A.reduceFiltration p.1 (ρ • u))
      ((𝒮 p).pushforward (ρ • uo p)) ≤ ρ * tau2 n a s ∧
      ApproxPrimeShift (restrictTo (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * tau2 n a s)) ∧
      Lower (restrictTo (insert (c.name n) I)) x (ρ • uo p) (fun E => s.lambdaNNReal • (T.low p).G j E) (2 * tau2 n a s) :=
    (hst.good.conj2 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, growthLabelVertex, -, -⟩ := hPrimeBounds hadm p
      have hNLeJ : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.logModulusBounds
        nlinarith
      obtain ⟨hP, hL⟩ := hChainBounds (T.low p) c hnum growthLabelVertex hSizeStep hTwoLeSize hst.mem hnI
          (hst.fix p) hab hpp hMJPowLeSize hNLeJ i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [ArithmeticModel.reduce_smul, TowerTransport.pushforward_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨liftWitness, hlift⟩ := hRationalApprox (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans hScaleBound)
    hsrc hY (hDistControl.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * firstErrorBound n a s + (2 * firstErrorBound n a s + 3 * s.invLambdaPow 1) ≤ 9 * firstErrorBound n a s := by linarith
  have hErrorSumLe : 2 * firstErrorBound n a s + 2 * s.invLambdaPow 1 ≤ 9 * firstErrorBound n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hDistControl.conj2 liftWitness).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV hVAux => ?_⟩
  · obtain ⟨hnum, growthLabelVertex, -, -⟩ := hPrimeBounds hadm p
    have low := hShiftLevelLower hnum hj (hsrc p) (hY p) (DigitPartitions.symmetric_smul ((T.low p).good j).symmetric2 _)
      ((((T.low p).good j).le_partition growthLabelVertex).smul _) hlo
    have up := hShiftPartitionBound hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans hNFourth⟩
    have e := hDiagonalPartition (T.high p) E' (Locality.uniform_snd_of_pair h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans hNCubeLe
  · obtain ⟨w, hw, hl⟩ := hlift V hV hVAux
    exact ⟨w, hw.mono hPowAux hEightLower, hl.mono hErrorSumLe hNLe⟩

end ArithmeticCore.E.PreliminaryApproximation
