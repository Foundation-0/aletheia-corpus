/- Reading edition
Combines shift models, chain estimates, and rational approximation to establish the
initial column, then derives diagonal approximation from variance and scale bounds.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationInvariants

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio)

private theorem scale_bounds_of_depth_exp_lower [K : logT] {n a : ℕ} {s : Sc} [Scale3.Control (n : ℝ)] (h : ScaleAssumptions n a s)
    (h6 : tOfScale s ^ 6 ≤ firstErrorBound n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ tOfScale s ∧ 0 < firstErrorBound n a s ∧ tOfScale s * firstErrorBound n a s ≤ 1 ∧ tOfScale s ^ 6 ≤
        firstErrorBound n a s * s.lam ∧
      tau2 n a s * tOfScale s = firstErrorBound n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, hExponentLe6, hbe, -⟩ := h.ok
  unfold logT.T at hT
  have hm : (n : ℝ) ≤ K.m := Scale3.Control.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have hMSuccLeCube : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ tOfScale s := by nlinarith
  have hOneLeT4 : 1 ≤ tOfScale s := by nlinarith
  have hTPos3 : 0 < tOfScale s := by linarith
  have hinv : (tOfScale s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT4
  have he0 : 0 < firstErrorBound n a s := by unfold firstErrorBound invLogPow; positivity
  have he1 : firstErrorBound n a s ≤ (tOfScale s)⁻¹ := by
    unfold firstErrorBound invLogPow
    simpa using pow_le_pow_of_le_one (by positivity) hinv
        (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : tOfScale s * firstErrorBound n a s ≤ 1 := by
    calc tOfScale s * firstErrorBound n a s ≤ tOfScale s * (tOfScale s)⁻¹ := mul_le_mul_of_nonneg_left he1 hTPos3.le
      _ = 1 := mul_inv_cancel₀ hTPos3.ne'
  have hFirstErrorLeOne : firstErrorBound n a s ≤ 1 := he1.trans hinv
  have hOneLeLam2 : 1 ≤ s.lam := (one_le_pow₀ hOneLeT4).trans hExponentLe6
  have hFirstErrorCubeLe : firstErrorBound n a s ^ 3 ≤ firstErrorBound n a s := by
    calc firstErrorBound n a s ^ 3 = firstErrorBound n a s * firstErrorBound n a s ^ 2 := by ring
      _ ≤ firstErrorBound n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le hFirstErrorLeOne) he0.le
      _ = firstErrorBound n a s := mul_one _
  refine ⟨ht, he0, hte, h6.trans (mul_le_mul_of_nonneg_right hFirstErrorCubeLe (by linarith)), ?_, hOneLeLam2, ?_⟩
  · unfold tau2; field_simp
  · exact (pow_le_pow_right₀ hOneLeLam2 (by have := K.be_lower_bound; omega)).trans hbe

private theorem initial_column_error_bounds {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N)
    (he : 0 < ε)
    (hte : t * ε ≤ 1) (h6 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have hOneLeT4 : 1 ≤ t := by nlinarith
  have hTPos3 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le hOneLeT4) hte
  have hTLeSixth : t ≤ t ^ 6 := le_self_pow₀ hOneLeT4 (by norm_num)
  have hLamLower : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) h6)
  have hlt : t ^ 6 ≤ l := h6.trans (by nlinarith)
  have hOneLeLam2 : 1 ≤ l := hOneLeT4.trans (hTLeSixth.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact hTLeSixth.trans h6) hTPos3
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2
      (by nlinarith [mul_pos hTPos3 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hLamLower.le
  have hNMulTauLe : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hTTauLe : t * τ ≤ t * (τ * t) := by nlinarith
  have hRhoTauLe : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ hOneLeT4
  have hTwoLeLTSq : 2 ≤ l * t ^ 2 := by nlinarith
  have hRhoMulLeTwoMul : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
  have hFourSqLeSixth : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have hLFifthNonneg : 0 ≤ l ^ 5 := by positivity
  have hRhoLFifthLe : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ hLFifthNonneg
  have hTwoLFifthLeSixth : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith,
      ?_, hOneLeLam2⟩
  · nlinarith [pow_le_pow_right₀ hOneLeLam2 (show 5 ≤ 255 by norm_num),
        pow_le_pow_right₀ hOneLeLam2 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ hLamLower]
    nlinarith

private theorem lambda_div_lower_scale_le_two [logT] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ tOfScale s) :
    ((s.lambdaNNReal / lowerScaleNN (etaOfScale s) s.lambdaNNReal : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : etaOfScale s ≤ 1 := by unfold etaOfScale; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hEtaNonneg : 0 ≤ etaOfScale s := by unfold etaOfScale; positivity
  have hLamCoe : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((lowerScaleNN (etaOfScale s) s.lambdaNNReal : ℝ≥0) : ℝ) = s.lam * (1 - etaOfScale s / 4) := by
    rw [lowerScaleNN, hLamCoe, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, hLamCoe, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem initial_column (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds)
    (hFixedPoint2 : ApproximateFixedPoint)
    (hChainShift : ChainShiftAndLowerBounds) (hShiftLevel2 : ShiftLevelExistence) (hRationalApprox2 : RationalApproximation)
    (hPartitionBound4 : ShiftLevelPartitionBound)
    (hShiftLevelLower : ShiftLevelLowerBound) (hDiagonalPartition : DiagonalPartitionIdentity) : InitialColumn := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [levelApproxInvariant, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, h6, -, -, -, hPolyWitness, hScaleAux2⟩ := hScaleBounds hadm
  obtain ⟨ht, he0, hte, hScaleAux, hτ, hOneLeLam2, hScaleBound⟩ := scale_bounds_of_depth_exp_lower hadm h6
  have hOneLeT4 : 1 ≤ tOfScale s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ hOneLeLam2).trans hScaleBound
  have hmono : Monotone fun k => (s.budget n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := hPolyWitness k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.budget n 10 k) : (0 : ℝ) ≤ _)]
  have hLamLower : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(tOfScale s * firstErrorBound n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) hLamLower
    refine ⟨fun _ _ => 0, fun _ g _ _ => action_zero g, ForMostGoodPrimes.of_forall2 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.zero_of_estimates hA).mono (by positivity) (by positivity),
          ForMostGoodPrimes.of_forall2 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [fixedProj, CompleteCATZeroSpace.proj_eq_self ((globally_fixed_closed_subcone (X := (𝒮 p).W.M.F)).1.closed_convex_nonempty globally_fixed_closed_subcone.2)
          (fun g => action_zero g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.reduceFiltration p.1 0) ((𝒮 p).pushforward ((fun _ => (0 : (𝒮 p).W.M.F)) (reduce2 p.1 0 ∘ E)))
            = norm2 (A.reduceFiltration p.1 (0 : A.M.F)) := by rw [TowerTransport.pushforward_zero]; rfl
        _ = norm2 (0 : A.M.F) := (reduce_firstMoment_and_norm _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := hFixedPoint2 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (SizedIndex.size (k : CoordSlot))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ restrictTo (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.lambdaNNReal / lowerScaleNN (etaOfScale s) s.lambdaNNReal
  have hρ : (ρ : ℝ) ≤ 2 := lambda_div_lower_scale_le_two hOneLeLam2 hOneLeT4
  obtain ⟨hN2, hNCubeLe, hNFourth, hNLe, hPowAux, hEightLower, hR, hB, hti, -⟩ :=
    initial_column_error_bounds (N := n) ht (Nat.cast_nonneg _) he0 hte hScaleAux hτ hρ
  replace hti : s.invLambdaPow 1 ≤ firstErrorBound n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.budget n 10 (2 * n + 50)
  have hTwoLeSize : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, ShiftModelParameters (restrictTo (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := hPrimeBounds hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨Locality.loc_restrict _, hx ▸ FiniteProbability.nondegenerate_coord (hTwoLeSize i) _,
      (stabilizer_fixed_closed_subcone _).1.smul ρ _ ((hst.fix p).mono (SupportedStabilizerProjections.restrict_determinedBy_of_subset (Finset.subset_insert _ _))),
          ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := hPolyWitness (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.budget n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) :=
          Real.log_nonneg (by exact_mod_cast (hTwoLeSize 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := hTwoLeSize i; exact_mod_cast (show 0 < size n s i by omega))
                (hmono (Nat.sub_le _ _))
        _ ≤ tOfScale s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.partitionEntropy.2.2
  choose Y hY using fun p => hShiftLevel2 s.lambdaNNReal (hsrc p)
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
  have hScaledDistBound : ForMostGoodPrimes (2 * firstErrorBound n a s) fun p => dist (A.reduceFiltration p.1 (ρ • u)) ((𝒮 p).pushforward (ρ • uo p)) ≤
      ρ * tau2 n a s ∧
      ApproxPrimeShift (restrictTo (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * tau2 n a s)) ∧
      Lower (restrictTo (insert (c.name n) I)) x (ρ • uo p) (fun E => s.lambdaNNReal • (T.low p).G j E)
               (2 * tau2 n a s) :=
    (hst.good.conj2 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, growthLabelVertex, -, -⟩ := hPrimeBounds hadm p
      have hNLeJ : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.partitionEntropy
        nlinarith
      obtain ⟨hP, hL⟩ := hChainShift (T.low p) c hnum growthLabelVertex hSizeStep hTwoLeSize hst.mem hnI
          (hst.fix p) hab hpp hMJPowLeSize hNLeJ i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [ArithmeticModel.reduce_smul, TowerTransport.pushforward_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨liftWitness, hlift⟩ := hRationalApprox2 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans hScaleBound)
    hsrc hY (hScaledDistBound.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * firstErrorBound n a s + (2 * firstErrorBound n a s + 3 * s.invLambdaPow 1) ≤ 9 * firstErrorBound n a s := by linarith
  have hErrorSumLe : 2 * firstErrorBound n a s + 2 * s.invLambdaPow 1 ≤ 9 * firstErrorBound n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hScaledDistBound.conj2 liftWitness).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_,
      fun V hV hVAux => ?_⟩
  · obtain ⟨hnum, growthLabelVertex, -, -⟩ := hPrimeBounds hadm p
    have low := hShiftLevelLower hnum hj (hsrc p) (hY p) (DigitPartitions.symmetric_smul ((T.low p).good j).symmetric2 _)
      ((((T.low p).good j).le_partition growthLabelVertex).smul _) hlo
    have up := hPartitionBound4 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans hNFourth⟩
    have e := hDiagonalPartition (T.high p) E' (Locality.uniform_snd_of_pair h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans hNCubeLe
  · obtain ⟨w, hw, hl⟩ := hlift V hV hVAux
    exact ⟨w, hw.mono hPowAux hEightLower, hl.mono hErrorSumLe hNLe⟩

end ArithmeticCore.E.Admissible9

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Admissible9
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow)

private theorem iterated_prepend_zero {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
    {η l : ℝ}
    (L : OrderedLevels D η l) (j : ℕ) : prependedLevel L 0 j = L.G j := by
  cases j <;> rfl

private theorem dyadic_scale_nonneg {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ windowLogWidth η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem approximation_on_diagonal (hPrimeBounds : PrimeParameterBounds) (hScaleBounds : ScaleBounds)
    (hVarianceDist : VarianceDistanceBound) :
    DiagonalApproximation := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V hVMem hV
  have hs : ArithmeticCore.Scale3.ScaleBounds3 s := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_scale_bounds s adm.ok
  obtain ⟨hScaleGeOne, hScaleStep, -, unit, hScaleRatio, hScaleTail, -, -⟩ := hScaleBounds adm
  obtain ⟨y, eqv, hRound, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have hJ := hs.J
  have hLamCoe := hs.lambdaNNReal
  have hbase : 1 ≤ s.baseSizeBound n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V hVMem fun ω => (hV ω).trans (by
    exact_mod_cast ImportedChain.budget_mono2 hbase (by unfold ex; omega))
  have hWGeOne : (1 : ℝ) ≤ widthDenominator n a s := by exact_mod_cast hScaleGeOne
  have hΘ : 1 ≤ errorScaleFactor a s := by linarith
  have hε0 : 0 < firstErrorBound n a s := hs.errorBound_pos _
  have hinv : (tOfScale s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hErrLeOne : firstErrorBound n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : firstErrorBound n a s ≤ √(tOfScale s * firstErrorBound n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hPowLe : errorScaleFactor a s ^ j ≤ errorScaleFactor a s ^ n := pow_le_pow_right₀ hΘ hj
  have hPowSqrtNonneg : 0 ≤ errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) := by positivity
  have hPowSqrtLe : errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) * errorScaleFactor a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right hPowLe (Real.sqrt_nonneg (tOfScale s * firstErrorBound n a s))
    nlinarith
  have hInvPos : 0 < invLogPow s a := hs.errorBound_pos a
  have hEBound : invLogPow s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hMulInv : tOfScale s ^ a * invLogPow s a = 1 := by
    rw [ArithmeticCore.Scale3.invLogPow, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : errorScaleFactor a s * invLogPow s a ^ 2 = tOfScale s ^ 2 := by
    calc errorScaleFactor a s * invLogPow s a ^ 2 = tOfScale s ^ 2 * (tOfScale s ^ a * invLogPow s a) ^ 2 := by rw [errorScaleFactor]; ring
      _ = tOfScale s ^ 2 := by rw [hMulInv]; ring
  have hXE : errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) * 10000 ≤ invLogPow s a ^ 2 := by
    have : errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) * tOfScale s ^ 2 ≤ invLogPow s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have hErrLeSqrt : errorScaleFactor a s ^ j * firstErrorBound n a s ≤ errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hExponentLe6 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have hHundredLe : 100 ≤ invLogPow s a * s.lam := by
    have := adm.ok.pow_le_lam hExponentLe6
    rw [pow_succ] at this
    nlinarith
  have hPowLeLam : errorScaleFactor a s ^ j ≤ s.lam := by
    rw [errorScaleFactor, ← pow_mul]
    refine adm.ok.pow_le_lam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : PrimeInDyadicInterval 10 s.J, (ApproxLe (errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) * s.lam)
      (fun E => s.lambdaNNReal • (T.low p).G j E) (y p) ∧
      (ApproxLe (errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s) * s.lam) (y p) fun E =>
          s.lambdaNNReal • prependedLevel (T.high p) (j - j) j E) ∧
      ∀ E, Uniform2 E → norm2 (fixedProj (y p E)) ≤ 2 * (errorScaleFactor a s ^ j * firstErrorBound n a s * s.lam)) →
      ∀ E, Uniform2 E → dist (y p E) (s.lambdaNNReal • (T.low p).G j E) ≤ 3 / 5 * invLogPow s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, iterated_prepend_zero] at up
    have hEtaNonneg2 : 0 ≤ etaOfScale s := by unfold etaOfScale; positivity
    have hEtaLeOne : etaOfScale s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hTwoDivLe : (2 : ℝ) / widthDenominator n a s ≤ 2 := div_le_self (by norm_num) hWGeOne
    have hNonneg : 0 ≤ windowLogWidth (enlargedWidth n a s) :=
      dyadic_scale_nonneg (add_nonneg hEtaNonneg2 (by positivity)) (show etaOfScale s + 2 / widthDenominator n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ tOfScale s := (ArithmeticCore.Scale3.nat_succ_le_T n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hJEtaLe : (j : ℝ) * etaOfScale s ≤ 1 :=
      calc (j : ℝ) * etaOfScale s ≤ tOfScale s * (tOfScale s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hEtaNonneg2
        _ = (tOfScale s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have hPrime := hVarianceDist (T.high p) (T.low p) (hPrimeBounds adm p).2.2.1 (hPrimeBounds adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' hNonneg).trans hScaleTail)
      ((mul_le_mul_of_nonneg_left hs.variance_le_two (Nat.cast_nonneg j)).trans hJEtaLe) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (windowLogWidth (enlargedWidth n a s) - windowLogWidth (etaOfScale s)) ≤ invLogPow s a ^ 2 / 4 := by
      rcases le_total 0 (windowLogWidth (enlargedWidth n a s) - windowLogWidth (etaOfScale s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans hScaleRatio
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.lambdaNNReal • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at hPrime ⊢
    rw [hLamCoe] at hPrime
    set X := errorScaleFactor a s ^ j * √(tOfScale s * firstErrorBound n a s)
    have hLamLower : 0 ≤ s.lam := by linarith [sq_nonneg (tOfScale s)]
    have hν : X * s.lam + 2 * (errorScaleFactor a s ^ j * firstErrorBound n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right hErrLeSqrt hLamLower]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) hInvPos.le hEBound]
    have h₂ : (X * s.lam + 2 * (errorScaleFactor a s ^ j * firstErrorBound n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (errorScaleFactor a s ^ j * firstErrorBound n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * invLogPow s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hX1 hPowSqrtNonneg]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * invLogPow s a ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * invLogPow s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (invLogPow s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * invLogPow s a ^ 2) := by linarith
        _ ≤ (3 / 5 * invLogPow s a * s.lam) ^ 2 := by linarith [sq_nonneg (invLogPow s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hLamLower : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < tOfScale s)
                                     (by linarith : (0 : ℝ) < tOfScale s)]
  have hLamNeZero : s.lambdaNNReal ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at hLamCoe; linarith
  have hApproxSum : ArithmeticCore.Scale3.GoodApprox 𝒮 (9 * errorScaleFactor a s ^ j * firstErrorBound n a s + 9 * errorScaleFactor a s ^ j * firstErrorBound n a s)
      (errorScaleFactor a s ^ j * firstErrorBound n a s + 3 / 5 * invLogPow s a) (s.lambdaNNReal⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine ForMostGoodPrimes.mono (ForMostGoodPrimes.conj2 lift hRound) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (RowInterpolation.nondegenerate_reduce hj hE.1)
    rw [← (𝒮 p).dist_pushforward, TowerTransport.pushforward_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := MetricCone.dist_smul_smul s.lambdaNNReal (A.reduceFiltration p.1 (s.lambdaNNReal⁻¹ • u)) ((𝒮 p).pushforward ((𝒮 p).T.G j E))
    rw [ArithmeticModel.reduce_smul, smul_smul, mul_inv_cancel₀ hLamNeZero, one_smul, hLamCoe, ← ArithmeticModel.reduce_smul,
        T.link p j] at h₃
    show dist _ ((𝒮 p).pushforward ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hLamLower
  have hSqLe : invLogPow s a ^ 2 ≤ invLogPow s a := pow_le_of_le_one hInvPos.le hEBound two_ne_zero
  have hHundredInvLe : 100 * invLogPow s a ≤ 1 := hs.hundred_mul_errorBound_le_one adm.accuracy
  obtain ⟨G, hG, hG2⟩ := ArithmeticCore.Scale3.eventually_scale_iff.1
      (ArithmeticCore.Scale3.eventually_approx_bounded_radius (n := n) hA (le_refl 10) 1
    (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.G_norm_sq_and_gaussian_moments _ hj E hE).2, ArithmeticCore.Scale3.eventually_scale_iff.1 (ArithmeticCore.Scale3.eventually_tower_norm_le_one n) s adm.ok
          (𝒮 p).T j hj E hE,
        (((𝒮 p).T.G_equivariant _ hj).inFixedPolar E hE).firstMoment⟩) hVMem (by linarith) (by linarith)
            (hu.smul hA s.lambdaNNReal⁻¹) hApproxSum
  have hti : s.invLambdaPow 1 * (invLogPow s a * s.lam) = invLogPow s a := by
    rw [show s.invLambdaPow 1 * (invLogPow s a * s.lam) = invLogPow s a * (s.lam * s.invLambdaPow 1) by ring, hs.lam_mul_exceptionRate_one, mul_one]
  have hMulLe := mul_le_mul_of_nonneg_left hHundredLe (hs.exceptionRate_pos 1).le
  refine ⟨G, hG.mono le_rfl ?_, hG2.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, hLamCoe]
  calc s.lam⁻¹ * (3 * errorScaleFactor a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.hundred_le_lam]
    _ = s.lam ^ 256 := by ring
end ArithmeticCore.E.Admissible9

end

end
