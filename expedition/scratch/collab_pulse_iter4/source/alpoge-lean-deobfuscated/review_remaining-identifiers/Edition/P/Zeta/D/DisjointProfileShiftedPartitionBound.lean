/- Reading edition
Shows that a common negative translation preserves joint nondegeneracy and bounds the Gram
pairing of gathered disjoint binary profiles with the translated partition.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.C.CombinedPointDistanceAndGramTransfer
public import P.Zeta.G.GatheredProfileGeometry
public import P.ZeroEstimates.B.BoxSumNormAndZeroProfilePairing
public import P.Zeta.S.ShiftedConeMerging
public import P.Zeta.S.ShearApproximation
public import P.Zeta.D.DisjointProfileTransvectionGram
public import P.ZeroEstimates.S.SelectorSlotConeNormApproximation
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem nondegenerate_pair_neg_shift_family {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : SampleDomain → ResidueVector w.D q') (inputFamily : κ → SampleDomain → ResidueVector w.D q) (hU : Uniform2 (pair2 X fun o k => inputFamily k o)) :
    Uniform2 (pair2 X fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := nondegenerate_pair_iff.1 hU
  have hs := Indep.shearMatrix hY hXY.symm fun x : ResidueVector w.D q' =>
    Equiv.addRight (fun _ : κ => coordReduce (w.galoisConjugateBasis 1) q (-lift2 (w.galoisConjugateBasis 1) x))
  exact nondegenerate_pair_iff.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem grid_box_weighted_degree_le {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → GaloisWeightFamily L)
    (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (hS : ∀ k, ShiftChainCondition w sc c B m (S k)) (hsum : ShiftChainCondition w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → totalCrossEnergy m (S k) (S l) = 0) (hPairZeroOne : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q')
    (hqScaledLe : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : SampleDomain → ResidueVector w.D q') (inputFamily : κ → SampleDomain → ResidueVector w.D q)
    (hU : Uniform2 (pair2 X fun o k => inputFamily k o)) :
    Uniform2 (pair2 X fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) ∧
      dist ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂
          partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o))
        (R.evalOrZero (∑ k, S k) q' X ⊞₂ partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      pairing2 (coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k))
               (partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := nondegenerate_pair_neg_shift_family X inputFamily hU
  obtain ⟨hX, hPairMapNondegenerate, -⟩ := nondegenerate_pair_iff.1 hU
  have hEachPairNondegenerate : ∀ k, Uniform2 (inputFamily k) := ((nondegenerate_family_iff (E := inputFamily)).1 hPairMapNondegenerate).1
  have hTransvectionLoc : Loc (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) := (nondegenerate_pair_iff.1 hAU).2.1.1
  have hSecondNondegenerate := (nondegenerate_pair_iff.1 hAU).2.1
  obtain ⟨hm1, hmn, g, hApply, hBetaLeB, -⟩ := id hsum
  have hn : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds hm1 hmn
  obtain ⟨-, hT', hDepthScaleAux, -⟩ := InfiniteDepthScaling.depth_fields_eq sc m
  have hT := sc.hundred_le_T
  have he0 := sc.tPowInvPos
  have hScaleProperty := sc.tauPos
  have hEMulTSqNonneg : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc := w.card_index_le_scale
  have hOneLeBoxBound : 1 ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hBoxBoundLeDepthT : w.supportedSet ≤ (InfiniteDepthScaling.depth sc m).T :=
    (le_self_pow₀ hOneLeBoxBound (by norm_num : (10 : ℕ) ≠ 0)).trans hApply.2.2.2
  have hDepthSupportedOn : w.Support2 (InfiniteDepthScaling.depth sc m).ω := hApply.2.2.1.supported4
  have hCardKappaLeT : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPairHeightLeTSq : H (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) ≤ sc.T ^ 2 := by
    refine (ZeroEstimates.entropy_le_log_card hTransvectionLoc).trans ?_
    have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have hLogFunctionCardEq : Real.log (Fintype.card (κ → ResidueVector w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [hLogFunctionCardEq]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul hCardKappaLeT hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, IsDecreasingProfile m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, hForAllTau⟩ := hS k
    exact ⟨(hForAllTau τ).1, (hForAllTau τ).2.2⟩
  have hEachProfileCondition : ∀ i : κ × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have hEntriesZeroOrOne : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => hPairZeroOne i.1 i.2
  have hZeroShiftChain : ShiftChainCondition w sc c B m (0 : GaloisWeightFamily L) :=
    ⟨hm1, hmn, g, hApply, hBetaLeB, fun τ => ⟨ZeroEstimates.Field.Quantitative2.PlainLimit.ConeEstimates2.ScaleEstimates7.isDecreasingProfile_zero m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, hInvBetaLeTau⟩, -, -, hTPowLeBeta, hBetaLeLo, -⟩ := hApply.1
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hOneLeTauMulBeta : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hInvBetaLeTau hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  have hOneLeBetaMulT : 1 ≤ g.β * sc.T := by nlinarith
  have hBetaMulTLeLo : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ hOneLeBetaMulT hc
    rw [pow_one] at this
    exact this.trans hBetaLeLo
  have hTenCardDLeT : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have hBoxBoundPowTenLeDepthT := hApply.2.2.2
    rcases le_or_gt w.supportedSet 10 with h | h
    · nlinarith
    · have h2 : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hTLeTauMulLo : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left hBetaMulTLeLo hScaleProperty.le, mul_le_mul_of_nonneg_right hOneLeTauMulBeta (by linarith : (0 : ℝ) ≤ sc.T)]
  have hOneLeLo : 1 ≤ sc.lo := by linarith
  have hPrimePowerRatioBounds : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q' := by
    intro P hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) hPLeY
    have hYPowNonneg : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have hPPowLeYPow : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY m
    have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 hScaleProperty.le, mul_le_mul_of_nonneg_left hTLeTauMulLo hYPowNonneg,
        mul_le_mul_of_nonneg_left hTenCardDLeT hYPowNonneg]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left hOneLeLo hYPowNonneg, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ hqPrimePos]
      nlinarith [mul_le_mul_of_nonneg_left hPPowLeYPow (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast hPPowLeYPow.trans h2
  have hCardQPrimeDivQLeTauEighth : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ hQPos]; linarith
  have hx := R.hApproximation8 m S (fun _ => q) inputFamily (fun _ => (1 : ℝ≥0)) hCardKappaLeT hS (fun _ => hq) hEachPairNondegenerate (fun _ => le_rfl)
  have hx' := R.hApproximation8 (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.hApproximation8 (ν := Unit) m (fun _ => (0 : GaloisWeightFamily L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hZeroShiftChain) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hUnitBoxSumEq : ∀ y : w.W.M.F, (coneSum (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [coneSum]
  simp only [one_smul] at hx hx' hx0
  rw [hUnitBoxSumEq] at hx' hx0
  rw [R.zero] at hx0
  have hPrimeFamilyCondition : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n))
      (ε : ℝ) (V : Unit → SampleDomain → 𝓞 L), w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n ε E' V → Uniform2 (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n)),
      Uniform2 (fun o i => E' i o) → ∀ i, w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n 0 (E' i) = 0 := fun P E' hRenamed i =>
    ZeroEstimates.Field.Quantitative2.PlainLimit.ConeEstimates2.ScaleEstimates7.cone_zero_profile w.toBase5 P _ (((nondegenerate_family_iff (E := E')).1 hRenamed).1 i)
  have hSmallCardCase : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n)),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ E' (fun _ => w.galoisIntegerLift 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) ∧
      Uniform2 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (i.2 • lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (inputFamily i.1) (fun o' => -w.galoisIntegerLift 1 X o') o))) ∧
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.evalOrZero P (InfiniteDepthScaling.depth sc m).n
          (i.2 • lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (inputFamily i.1) (fun o' => -w.galoisIntegerLift 1 X o') o)))
        (fun k => w.galoisIntegerLift 1 (inputFamily k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.SubFamily := hDepthSupportedOn hP
    obtain ⟨he1, hPrimeRatioSecond⟩ := hPrimePowerRatioBounds P hP
    obtain ⟨E', hEPrimeSpec3, hEachNondeg, hIndexJ, hApproximation10⟩ :=
      ShearApproximation3.prime_power_reduction_estimate w hSp (n := (InfiniteDepthScaling.depth sc m).n) (Or.inr h1) hPrimeRatioSecond X inputFamily hU
    exact ⟨E', ⟨hEPrimeSpec3.1, fun α τ' => (hEPrimeSpec3.2 α τ').trans (by linarith)⟩, hEachNondeg, hIndexJ,
      ⟨hApproximation10.1, fun α τ' => (hApproximation10.2 α τ').trans (by linarith)⟩⟩
  have hN : norm2 (coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (ZeroEstimates.Field.Quantitative2.ZeroProfileEstimates.norm_finsetBoxSum_le w _ _).trans ?_
    have h1 : ∀ k, norm2 (R.evalOrZero (S k) q (inputFamily k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.norm_gather_sq_le2 hc hTwoLeC3 (hS k) hq (hEachPairNondegenerate k)
      have h3 : 0 ≤ norm2 (R.evalOrZero (S k) q (inputFamily k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, norm2 (R.evalOrZero (S k) q (inputFamily k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have hZeroLeCardMulHalfT : norm2 (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [norm2, dist_self]; positivity
  have hEMulTCubeNonneg : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have hETSqLeETCube : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) hEMulTSqNonneg]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [coneSum, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o))
            (R.evalOrZero (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine dist_combined_le_of_cone_dist hBoxBoundLeDepthT hDepthSupportedOn hx hx' hTransvectionLoc hTransvectionLoc hPairHeightLeTSq hPairHeightLeTSq le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.SubFamily := hDepthSupportedOn hP
            haveI : NeZero ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', hEPrimeSpec3, hEachNondeg, hIndexJ, hApproximation10⟩ := hSmallCardCase h1 P hP
            refine ⟨_, E', hApproximation10, hEPrimeSpec3, ?_⟩
            have hc' := ShiftedConeMerging.dist_eq2 w   hSp (fun i => S i.1 i.2) hEachProfileCondition hle hEntriesZeroOrOne (fun k l _ hkLeLam => absurd (Fintype.card_le_one_iff.1 h1 k l) hkLeLam) hSecondNondegenerate E' (hPrimeFamilyCondition P E' _ _ hEPrimeSpec3)
              hEachNondeg (fun i a => w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (i.2 • lift2 (w.galoisConjugateBasis 1) (a i.1))) hIndexJ
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk hEMulTSqNonneg]
    · have key : dist ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o))
            (R.evalOrZero (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine dist_combined_le_of_cone_dist hBoxBoundLeDepthT hDepthSupportedOn hx hx' hTransvectionLoc hTransvectionLoc hPairHeightLeTSq hPairHeightLeTSq le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, hRenamed, hd, -⟩ :=
            TransvectionPartitionGram.gram_cone_transvection_partition_bound S hc hS hsum hdisj hPairZeroOne hcard h2 hq hq' hqScaledLe X inputFamily hU P hP
          refine ⟨E, E', hE, hRenamed, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk hEMulTSqNonneg]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [coneSum]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ pairing2 ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂ (0 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ∧
            pairing2 ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂ (0 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine gram_combined_bounds_of_cone_gram hBoxBoundLeDepthT hDepthSupportedOn hx hx0 hTransvectionLoc hTransvectionLoc hPairHeightLeTSq hPairHeightLeTSq zero_le_one le_rfl hN hZeroLeCardMulHalfT ?_
            intro P hP
            have hSp : P ∈ w.SubFamily := hDepthSupportedOn hP
            haveI : NeZero ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', hEPrimeSpec3, hEachNondeg, hIndexJ, hApproximation10⟩ := hSmallCardCase h1 P hP
            refine ⟨_, E', hApproximation10, hEPrimeSpec3, ?_⟩
            have hc' := ShiftedConeMerging.gram_cone_partition_eq_zero     w hSp (fun i => S i.1 i.2) hEachProfileCondition hle hEntriesZeroOrOne (fun k l _ hkLeLam => absurd (Fintype.card_le_one_iff.1 h1 k l) hkLeLam) hSecondNondegenerate E'
              (hPrimeFamilyCondition P E' _ _ hEPrimeSpec3) hEachNondeg (fun i a => w.evalOrZero P (InfiniteDepthScaling.depth sc m).n (i.2 • lift2 (w.galoisConjugateBasis 1) (a i.1))) hIndexJ
            simp only [Pi.zero_apply, hz P E' (hPrimeFamilyCondition P E' _ _ hEPrimeSpec3), ZeroEstimates.Field.Quantitative2.PlainLimit.ConeEstimates2.ScaleEstimates7.finset_box_sum_zero6,
              MetricCone.zero_smul2, MetricCone.box_zero, MetricCone.zero_box, one_smul]
            erw [MetricCone.box_zero, MetricCone.zero_box]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [MetricCone.zero_smul2, MetricCone.box_zero, MetricCone.zero_box, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin hEMulTCubeNonneg]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ pairing2 ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂ (0 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ∧
            pairing2 ((coneSum Finset.univ fun k => R.evalOrZero (S k) q (inputFamily k)) ⊞₂ (0 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine gram_combined_bounds_of_cone_gram hBoxBoundLeDepthT hDepthSupportedOn hx hx0 hTransvectionLoc hTransvectionLoc hPairHeightLeTSq hPairHeightLeTSq zero_le_one le_rfl hN hZeroLeCardMulHalfT ?_
          intro P hP
          obtain ⟨E, E', hE, hRenamed, -, hip⟩ :=
            TransvectionPartitionGram.gram_cone_transvection_partition_bound S hc hS hsum hdisj hPairZeroOne hcard h2 hq hq' hqScaledLe X inputFamily hU P hP
          refine ⟨E, E', hE, hRenamed, ?_⟩
          simp only [Pi.zero_apply, hz P E' (hPrimeFamilyCondition P E' _ _ hRenamed), ZeroEstimates.Field.Quantitative2.PlainLimit.ConeEstimates2.ScaleEstimates7.finset_box_sum_zero6,
            MetricCone.zero_smul2, MetricCone.box_zero, MetricCone.zero_box, one_smul]
          erw [MetricCone.box_zero, MetricCone.zero_box]
          exact abs_le.1 hip
      simp only [MetricCone.zero_smul2, MetricCone.box_zero, MetricCone.zero_box, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin hEMulTCubeNonneg]
        _ = _ := by ring

end ZetaTheory.RealizationSystem
