/- Reading edition
Bounds a Gram pairing involving residue cone sums and a partition formed from
transvections under orthogonality and cardinality conditions on binary profiles.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.S.ShearApproximation
public import P.Zeta.C.CommonNegativeLiftTranslation
public import P.Zeta.S.ShiftedConeMerging
public import P.Zeta.M.ModulusRoundingWithNondegeneracy
public import P.Zeta.S.ShearModulusCompatibility
public import P.Zeta.A.AuxiliaryReductionBounds
public import P.Zeta.S.SignedDigitPrimeDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.S.ShiftInvarianceOfMixturesBeforeReduction
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.P.PartitionNormAndGramCompare
public import P.ZeroEstimates.T.TowerPlateauPartitionApproximation
public import P.ZeroEstimates.G.GramLowerBoundForApproximateAddition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.TransvectionPartitionGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.RealizationSystem.AuxiliaryReductionBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem gram_cone_transvection_partition_bound {w : Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → GaloisWeightFamily L)
    (hc : 1 ≤ c) (hS : ∀ k, ShiftChainCondition w sc c B m (S k)) (hsum : ShiftChainCondition w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → totalCrossEnergy m (S k) (S l) = 0) (hPairZeroOne : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hTwoLeCard : 2 ≤ Fintype.card κ) (hq : IsAdmissibleExtension w sc m q)
    (hq' : IsAdmissibleExtension w sc m q') (hqScaledLe : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : SampleDomain → ResidueVector w.D q')
    (inputFamily : κ → SampleDomain → ResidueVector w.D q) (hU : Uniform2 (pair2 X fun o k => inputFamily k o)) :
    ∀ P ∈ sc.ω.S, ∃ (E : κ × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n))
      (E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n)),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ E (fun k => w.galoisIntegerLift 1 (inputFamily k)) ∧
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ E' (fun _ => w.galoisIntegerLift 1 X) ∧
      dist ((coneSum Finset.univ fun i => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (S i.1 i.2) (E i)) ⊞₂
          w.reduce2 P (partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)))
        ((coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) =>
            w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n ((∑ k, S k) p.2) (E' p)) ⊞₂ w.reduce2 P (partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o))) ≤
        sc.e * sc.T ^ 2 ∧
      |pairing2 (coneSum Finset.univ fun i => w.toBase5.cone2 P (InfiniteDepthScaling.depth sc m).n (S i.1 i.2) (E i))
               (w.reduce2 P (partitionValue w.W (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)))| ≤ sc.e * sc.T ^ 2 := by
  classical
  intro P hP
  obtain ⟨k₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hm1, hmn, g, hBalance, -, -⟩ := hS k₀
  have hPMemSubFamily : P ∈ w.SubFamily := hBalance.2.2.1.2.1 hP
  rw [InfiniteDepthScaling.depth_n_of_bounds hm1 hmn]
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hTauNonneg := sc.tauPos
  have he0 := sc.tPowInvPos
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hCTenthLeT : w.supportedSet ^ 10 ≤ sc.T := hBalance.2.2.2
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hFourthRootPow : (sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hCardKappaFourthLeT : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by positivity) hcard 4).trans hFourthRootPow.le
  have hOneLeCardKappa : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 1 ≤ Fintype.card κ)
  have hCardKappaLeT : (Fintype.card κ : ℝ) ≤ sc.T := (le_self_pow₀ hOneLeCardKappa (by norm_num)).trans hCardKappaFourthLeT
  have hEightCardProdLeT : 8 * (Fintype.card κ : ℝ) * Fintype.card w.D ≤ sc.T := eight_mul_mul_le_of_pow_bounds hT hOneLeCardKappa hCardKappaFourthLeT hOneLeCardD hdc hCTenthLeT
  have hPowDivQPrimeLe : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / sc.T := primePow_div_le_tau_div_T w hc (hS k₀) hq' hP
  have hPowDivQLe : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / sc.T := primePow_div_le_tau_div_T w hc (hS k₀) hq hP
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; linarith)
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hTPos).2 (by linarith))
    linarith [sc.tauBound2]
  have hTauDivTLe : sc.τ / sc.T ≤ sc.τ / 100 := div_le_div_of_nonneg_left hTauNonneg.le (by norm_num) hT
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPPowPos : 0 < ((P : ℕ) ^ m) := pow_pos P.2.pos m
  have hTwicePPowLeQ : 2 * ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q := by
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ 1 / 100 := hPowDivQLe.trans (hTauDivTLe.trans (by linarith))
    rw [div_le_iff₀ hQPos] at this
    linarith
  have hPowLeQ : ((P : ℕ) ^ m) ≤ q := by exact_mod_cast (show ((((P : ℕ) ^ m) : ℕ) : ℝ) ≤ q by linarith)
  have hMulDivLe : ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) ≤ q := Nat.mul_div_le q ((P : ℕ) ^ m)
  have hLtAdd : q < ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) + ((P : ℕ) ^ m) := by
    have h1 := Nat.div_add_mod q ((P : ℕ) ^ m)
    have h2 := Nat.mod_lt q hPPowPos
    omega
  have hQLeTwice : (q : ℝ) ≤ 2 * (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by
    have : (q : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) + (((P : ℕ) ^ m) : ℕ) := by exact_mod_cast hLtAdd
    linarith
  have hRoundedQPos : (0 : ℝ) < (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) := by linarith
  haveI : NeZero ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) := ⟨by exact_mod_cast hRoundedQPos.ne'⟩
  obtain ⟨indexMap3, hU', hIndexMapSpec⟩ := ModulusRounding.exists_nondegenerate_rounded_modulus w hPowLeQ X inputFamily hU
  have hPPowLeQPrime : (P : ℕ) ^ m ≤ q' := by
    have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have : ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ 1 := hPowDivQPrimeLe.trans (hTauDivTLe.trans (by linarith))
    rw [div_le_one hqPrimePos] at this
    exact_mod_cast this
  obtain ⟨E', hShiftLift, hind, hBound, hApprox⟩ := ShearApproximation3.prime_power_reduction_estimate w hPMemSubFamily (n := m) (q := ((P : ℕ) ^ m * (q / (P : ℕ) ^ m)))
    (q' := q') (Or.inl (Dvd.intro _ rfl)) hPPowLeQPrime X indexMap3 hU'
  have hEightCardDLeT : 8 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    linarith [mul_le_mul_of_nonneg_right hOneLeCardKappa (show (0 : ℝ) ≤ 8 * Fintype.card w.D by positivity)]
  have t1 : (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q' ≤ sc.τ / 8 := by
    calc (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q'
        = (Fintype.card w.D : ℝ) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q') := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (sc.τ / sc.T) := mul_le_mul_of_nonneg_left hPowDivQPrimeLe (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hTPos (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left hEightCardDLeT hTauNonneg.le]
  have t2 : (Fintype.card w.D : ℝ) * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hRoundedQPos]
    have := mul_le_mul_of_nonneg_left hQLeTwice hTauNonneg.le
    linarith
  have hCardPowRatioLe : (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q ≤ sc.τ / 8 := by
    calc (Fintype.card κ : ℝ) * Fintype.card w.D * ((((P : ℕ) ^ m) : ℕ) : ℝ) / q
        = ((Fintype.card κ : ℝ) * Fintype.card w.D) * (((((P : ℕ) ^ m) : ℕ) : ℝ) / q) := by ring
      _ ≤ ((Fintype.card κ : ℝ) * Fintype.card w.D) * (sc.τ / sc.T) :=
          mul_le_mul_of_nonneg_left hPowDivQLe (by positivity)
      _ ≤ sc.τ / 8 := by
          rw [← mul_div_assoc, div_le_div_iff₀ hTPos (by norm_num)]
          linarith [mul_le_mul_of_nonneg_left hEightCardProdLeT hTauNonneg.le]
  have hPairTransvectionLoc : Loc (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) :=
    Loc.comp' hU.1 (fun p k => shiftByElement (w.galoisConjugateBasis 1) (p.2 k) (-ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) p.1))
  have hIndexTransvectionLoc : Loc (fun o k => w.shiftByIntegralVector 1 (indexMap3 k) (fun o' => -w.galoisIntegerLift 1 X o') o) :=
    Loc.comp' hU'.1 (fun p k => shiftByElement (w.galoisConjugateBasis 1) (p.2 k) (-ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) p.1))
  have hValCastInjective : Function.Injective (fun (z : κ → ResidueVector w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) (k : κ) (j : w.D) => (((z k j).val : ℕ) : ZMod q)) := by
    intro z z' h
    funext k j
    have h1 := congrFun (congrFun h k) j
    simp only at h1
    apply ZMod.val_injective
    have a1 : (((z k j).val : ℕ) : ZMod q).val = (z k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le hMulDivLe)
    have a2 : (((z' k j).val : ℕ) : ZMod q).val = (z' k j).val :=
      ZMod.val_cast_of_lt ((ZMod.val_lt _).trans_le hMulDivLe)
    rw [← a1, ← a2, h1]
  have hΓ : Real.log (Fintype.card (κ → ResidueVector w.D q)) ≤ sc.T ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have h1 := mul_le_mul hCardKappaLeT hq.2 (by positivity) hTPos.le
    have h2 : sc.T * sc.T = sc.T ^ 2 := by ring
    linarith
  have hδ : prob (fun o => (fun k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) ≠
      fun k j => (((w.shiftByIntegralVector 1 (indexMap3 k) (fun o' => -w.galoisIntegerLift 1 X o') o j).val : ℕ) : ZMod q)) ≤ sc.T * sc.τ := by
    refine (ShearModulusCompatibility.prob_shear_reduce_mismatch_le w hMulDivLe X inputFamily indexMap3 hU').trans ?_
    have hCardQPrimeRatioLe : (Fintype.card κ : ℝ) * Fintype.card w.D * q' / (((P : ℕ) ^ m * (q / (P : ℕ) ^ m)) : ℕ) ≤ Fintype.card κ * (sc.τ / 4) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left t2 (by positivity)
    have : (Fintype.card κ : ℝ) * (sc.τ / 4) ≤ sc.T * (sc.τ / 4) := mul_le_mul_of_nonneg_right hCardKappaLeT (by positivity)
    have h5 := hIndexMapSpec.trans hCardPowRatioLe
    have hTauLeTMulTau : sc.τ ≤ sc.T * sc.τ := le_mul_of_one_le_left hTauNonneg.le (by linarith)
    linarith
  have hdy : dist (w.reduce2 P (partitionValue w.W fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o))
      (w.reduce2 P (partitionValue w.W fun o k => w.shiftByIntegralVector 1 (indexMap3 k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ≤ 4 * sc.e / Real.sqrt sc.T := by
    refine (w.local_map_dist_le P _ _).trans ?_
    rw [← LowerBound.GlobalEstimates.ReductionOfMixedRows.partitionElement_comp_injective w.W _ hValCastInjective (fun o k => w.shiftByIntegralVector 1 (indexMap3 k) (fun o' => -w.galoisIntegerLift 1 X o') o)]
    exact dist_partition_le_of_close w sc hPairTransvectionLoc (Loc.comp' hIndexTransvectionLoc fun z k j => (((z k j).val : ℕ) : ZMod q)) hδ le_rfl hΓ
  have hOneLeSqrtT : 1 ≤ Real.sqrt sc.T := Real.one_le_sqrt.2 (by linarith)
  have hFourEDivSqrtLe : 4 * sc.e / Real.sqrt sc.T ≤ 4 * sc.e := div_le_self (by positivity) hOneLeSqrtT
  have hSSpec : ∀ i : κ × (L ≃ₐ[ℚ] L), IsDecreasingProfile m (S i.1 i.2) := fun i => by
    obtain ⟨-, -, g', -, -, hAlgebraicCondition⟩ := hS i.1
    exact (hAlgebraicCondition i.2).1
  have hSLeOne : ∀ (i : κ × (L ≃ₐ[ℚ] L)) j μ, S i.1 i.2 j μ ≤ 1 := fun i j μ => by
    obtain ⟨-, -, g', -, -, hAlgebraicCondition⟩ := hS i.1
    exact (hAlgebraicCondition i.2).2.2 j μ
  have hDistinctPairZero : ∀ k l τ, k ≠ l → crossEnergy m (S k τ) (S l τ) = 0 := by
    intro k l τ hkLeLam
    have h0 := hdisj k l hkLeLam
    unfold totalCrossEnergy at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => crossEnergy_nonneg _ _ _)).1 h0 τ (Finset.mem_univ _)
  have hOrthogonal3 : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram (P : ℕ) m (S k τ) (S l τ) = 0 := fun k l τ hkLeLam => by
    rw [ZeroEstimates.block_min_gram_eq_of_window_support w.uniform_zilber_pink_of_reduction (le_refl _)
      (ZetaTheory.RealizationSystem.GatheredGramLowerBounds.SignedDigitPrimeDistance.profile_support_lt_prime hc (hS k) hP τ)
      (ZetaTheory.RealizationSystem.GatheredGramLowerBounds.SignedDigitPrimeDistance.profile_support_lt_prime hc (hS l) hP τ)]
    exact hDistinctPairZero k l τ hkLeLam
  have hEPrimeNondeg : Uniform2 (fun o i => E' i o) := by convert hShiftLift.1
  have hSFamilyEstimate := ShiftedConeMerging.dist_eq2 w hPMemSubFamily (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) hSSpec hSLeOne (fun i => hPairZeroOne i.1 i.2) hOrthogonal3 (Locality.nondegenerate_snd_of_pair (CommonLiftTranslation.nondegenerate_pair_neg_lift_translate w X indexMap3 hU')) E' hEPrimeNondeg hind
    (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → ResidueVector w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.evalOrZero P m (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (z i.1))) hBound
  have hIp := ShiftedConeMerging.gram_cone_partition_eq_zero w hPMemSubFamily (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) hSSpec hSLeOne (fun i => hPairZeroOne i.1 i.2) hOrthogonal3 (Locality.nondegenerate_snd_of_pair (CommonLiftTranslation.nondegenerate_pair_neg_lift_translate w X indexMap3 hU')) E' hEPrimeNondeg
    hind (fun (i : κ × (L ≃ₐ[ℚ] L)) (z : κ → ResidueVector w.D ((P : ℕ) ^ m * (q / (P : ℕ) ^ m))) => w.evalOrZero P m (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (z i.1))) hBound
  refine ⟨fun i o => E' ((), i.2) o + w.evalOrZero P m (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (indexMap3 i.1) (fun o' => -w.galoisIntegerLift 1 X o') o)),
    E', ?_, ?_, ?_, ?_⟩
  · have h := nearResidues_of_perturb w hApprox hIndexMapSpec
    exact ⟨h.1, fun α τ' => (h.2 α τ').trans (by linarith)⟩
  · exact ⟨hShiftLift.1, fun α τ' => (hShiftLift.2 α τ').trans (by linarith)⟩
  · refine (dist_boxAdd_le_of_eq _ _ _
      (w.reduce2 P (partitionValue w.W fun o k => w.shiftByIntegralVector 1 (indexMap3 k) (fun o' => -w.galoisIntegerLift 1 X o') o)) ?_).trans ?_
    · simp only [Finset.sum_apply]
      exact hSFamilyEstimate
    · have hEightLeTSq : (8 : ℝ) ≤ sc.T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
      linarith [mul_le_mul_of_nonneg_left hEightLeTSq he0.le]
  · refine (abs_gram_le_of_gram_zero _ _ _ hIp).trans ?_
    have hnb := norm_box_le_add w P (fun i : κ × (L ≃ₐ[ℚ] L) => S i.1 i.2) hSSpec hSLeOne _ hBound
    have hMLogPLeT : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
      obtain ⟨-, hPBound⟩ := sc.bounded2 P hP
      have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPBound
      have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
      calc (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmn' hLogPNonneg
        _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLogPLeLogY (by positivity)
        _ ≤ sc.T := sc.depthBound2
    have hsq : Real.sqrt ((m : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt hMLogPLeT
    have hCardProdEq : (Fintype.card (κ × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card κ * Fintype.card w.D := by
      rw [Fintype.card_prod, Nat.cast_mul, PartitionNormBounds2.card_aut_eq_card_index w]
    have hSumNormBound : norm2 (coneSum Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (S i.1 i.2)
        (fun o => E' ((), i.2) o + w.evalOrZero P m (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (indexMap3 i.1) (fun o' => -w.galoisIntegerLift 1 X o') o)))) ≤
        Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T := by
      rw [← hCardProdEq]
      exact hnb.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hSqrtTPos : 0 < Real.sqrt sc.T := by linarith
    calc _ ≤ (Fintype.card κ * Fintype.card w.D * Real.sqrt sc.T) * (4 * sc.e / Real.sqrt sc.T) :=
          mul_le_mul hSumNormBound hdy dist_nonneg (by positivity)
      _ = 4 * (Fintype.card κ * Fintype.card w.D) * sc.e := by field_simp
      _ ≤ sc.e * sc.T ^ 2 := by
          have hTLeSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
          have h4 : 4 * ((Fintype.card κ : ℝ) * Fintype.card w.D) ≤ sc.T ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_right h4 he0.le]

end ZetaTheory.RealizationSystem.TransvectionPartitionGram
