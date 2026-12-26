/- Reading edition
Constructs a mixed-radix lift, computes its integer lift, and shows that sufficiently
close lifted rows yield close original rows under joint nondegeneracy and determination
hypotheses.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.Zeta.A.AffineLiftPartitionStability
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiltrationConstructionsAndMaps
public import P.Auxiliary.F.FiltrationJointMeasureMoments

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.MixedRadixDescent
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : SampleDomain → ResidueVector D Ω) (V : SampleDomain → ResidueVector D M) : SampleDomain → ResidueVector D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem nondegenerate_lift_of_pair {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : SampleDomain → ResidueVector D Ω)
    (V : SampleDomain → ResidueVector D M) (h : Uniform2 (pair2 X V)) : Uniform2 (lift X V) :=
  (RealizationSystem.liftWithHigh X V h).1

theorem galois_integer_lift_mixed_radix (E : ZeroDensityData2 L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : SampleDomain → ResidueVector E.w.D Ω)
    (V : SampleDomain → ResidueVector E.w.D M) (o : SampleDomain) :
    E.w.galoisIntegerLift 1 (lift X V) o = 1 * E.w.galoisIntegerLift 1 X o + (Ω : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (V o) := by
  simp only [Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have hVValLtM : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ hVValLtM
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem entropy_eq_card_mul_log {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : SampleDomain → ResidueVector D M) (hV : Uniform2 V) :
    H V = Fintype.card D * Real.log M := by
  rw [Uniform2.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem card_mul_log_top_le (E : ZeroDensityData2 L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have hPowLeZ : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hPowLeZ
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hOneLeZ (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.hundred_le]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans hLogZLe) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem field_point_ext_of_base_change : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m : ℕ) (a : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], IsAdmissibleExtension E.w E.sc m Ω → IsAdmissibleExtension E.w E.sc m (Ω * M) →
        IsAdmissibleExtension E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : SampleDomain → ResidueVector E.w.D Ω) (V : SampleDomain → ResidueVector E.w.D M)
        {Θ : Type} [Fintype Θ] (W : SampleDomain → Θ) (Y : SampleDomain → ResidueVector E.w.D N), Uniform2 (pair2 V (pair2 X W)) →
        determinedBy Y (pair2 X W) → Uniform2 Y →
        dist (E.restrictedGather a (Ω * M) (lift X V)) (E.restrictedGather a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.restrictedGather a Ω X) (E.restrictedGather a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm hMoment hmn ha Ω M N _ _ _ hOmegaPos hOmegaMulMLeTop hN hle X V Θ _ W Y hCover5 hY hNondegB hd
  haveI : E.w.toLocalExpansionData.W.IsDense := E.w.toLocalExpansionData.isDense
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hV : Uniform2 V := hCover5.toPaired
  have hXWNondeg : Uniform2 (pair2 X W) := hCover5.snd
  have hX : Uniform2 X := hXWNondeg.toPaired
  have hIndep19 : PrimeCoordinates.Indep V X := Indep.mono hCover5.linear_independent_of_cover (TowerApproximation.factors_through_self V) (TowerApproximation.fst_factors_through_pair X W)
  have hXVNondeg : Uniform2 (pair2 X V) := TowerApproximation.nondegenerate_pair_linear_forms hX hV hIndep19.symm
  have hL : Uniform2 (lift X V) := nondegenerate_lift_of_pair X V hXVNondeg
  have hAdmissible : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm, hmn, E.g, E.width_params_exist, E.hAdmit, ha⟩
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hEntropyVEq : H V = Fintype.card E.w.D * Real.log M := entropy_eq_card_mul_log V hV
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hLogMLeLogOmegaM : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have hLogLe12 : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [hEntropyVEq]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hLogMLeLogOmegaM hCardNonneg
      _ ≤ E.sc.T := hOmegaMulMLeTop.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hEntropyVLe : H V ≤ E.Z ^ 7 := by
    rw [hEntropyVEq]
    exact (mul_le_mul_of_nonneg_left (hLogMLeLogOmegaM.trans hLogLe12) hCardNonneg).trans (card_mul_log_top_le E)
  have hshift := E.ℛ.dist_shift_box_add_partition_le hc1 hAdmissible hOmegaPos hOmegaMulMLeTop hXVNondeg hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * ZeroEstimates.Field.lift2 (E.w.galoisConjugateBasis 1) v) (by
      rw [TowerApproximation.prob_eq_zero_of_impossible (fun o h => h (galois_integer_lift_mixed_radix E X V o))]
      exact div_nonneg E.sc.tauPos.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hEMulTSqLeEps : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hcR : 2 * k + 12 ≤ E.depth6 := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos hZPos _) (pow_le_pow_left₀ hZPos.le hZT _)
  have hd₁ : dist (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V) (E.ℛ.evalOrZero a Ω X ⊞₂ partitionValue E.w.W V) ≤ ε :=
    hshift.trans hEMulTSqLeEps
  obtain ⟨mappedB, hIs, hMappedBSpec⟩ := Uniform2.exists_representative_of_blocks hV hCover5.linear_independent_of_cover
  have htop : mappedB.top E.w.W = partitionValue E.w.W V := SignedDigitExpansion.Is.top (W := E.w.W) hIs
  have hPartitionMappedB : Filtration2.IsOpposite (partitionValue E.w.W V) (mappedB.neg2 E.w.W) := htop ▸ SignedDigitExpansion.of_equiv2 (W := E.w.W) mappedB
  have hAdapted8 : mappedB.IsAdapted E.w.W (E.ℛ.evalOrZero a Ω X) :=
    Invariant2.agreeOff (Invariant2.mono (E.ℛ.fix X hAdmissible hOmegaPos hX) (TowerApproximation.fst_factors_through_pair X W)) hMappedBSpec
  have hMappedBY : mappedB.IsAdapted E.w.W (E.ℛ.evalOrZero a N Y) := Invariant2.agreeOff (Invariant2.mono (E.ℛ.fix Y hAdmissible hN hNondegB) hY) hMappedBSpec
  have hkx : Filtration2.CancelsOnSteps (partitionValue E.w.W V) (mappedB.neg2 E.w.W) (E.ℛ.evalOrZero a Ω X) := htop ▸ SignedDigitExpansion.cancelsOnSteps_of_adapted hAdapted8
  have hPartitionMappedBY : Filtration2.CancelsOnSteps (partitionValue E.w.W V) (mappedB.neg2 E.w.W) (E.ℛ.evalOrZero a N Y) := htop ▸ SignedDigitExpansion.cancelsOnSteps_of_adapted hMappedBY
  have hxf : pairing2 (partitionValue E.w.W V) (E.ℛ.evalOrZero a Ω X) = 0 := by
    rw [← htop]; exact gram_eq_zero_of_on_adapted (SignedDigitExpansion.outputNode mappedB).1 (SignedDigitExpansion.on_top mappedB).1 hAdapted8
  have hyf : pairing2 (partitionValue E.w.W V) (E.ℛ.evalOrZero a N Y) = 0 := by
    rw [← htop]; exact gram_eq_zero_of_on_adapted (SignedDigitExpansion.outputNode mappedB).1 (SignedDigitExpansion.on_top mappedB).1 hMappedBY
  have hPartitionVSpec : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W V) := ZeroEstimates.Field.Quantitative2.partition_element_output (h := E.w.toLocalExpansionData) hV.1
  have hQuant : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (mappedB.neg2 E.w.W) := ZeroEstimates.Field.Quantitative2.block_neg_output (h := E.w.toLocalExpansionData) mappedB
  obtain ⟨witness, -, hSpec16⟩ := E.S.reduce_preserves_cancel_gram_box hPartitionVSpec hQuant hPartitionMappedB hkx
  obtain ⟨hBound2_3, hSpec2_2, -⟩ := E.S.reduce_preserves_cancel_gram_box hPartitionVSpec hQuant hPartitionMappedB hPartitionMappedBY
  have hOppositeSpec := E.S.isOpposite_reduce hPartitionVSpec hQuant hPartitionMappedB
  have hfm : (partitionValue E.w.W V).mean2 = 0 := ZeroEstimates.Field.Quantitative2.InAdaptedPathRange.first_moment_eq_zero2 hPartitionVSpec
  have hgm := E.S.res.degree_reduce (partitionValue E.w.W V)
  have hNormLeZPowFour : norm2 (partitionValue E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : norm2 (partitionValue E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [normFromZero_partitionElement_sq hV.1]
      calc H V ≤ E.Z ^ 7 := hEntropyVLe
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ hOneLeZ (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.restrictedGather a (Ω * M) (lift X V)) (E.restrictedGather a N Y) with hδ
  have hDeltaNonneg : 0 ≤ δ := dist_nonneg
  have hGramLeNormMulDelta : pairing2 (E.restrictedGather a (Ω * M) (lift X V)) (E.S.reduce2 (partitionValue E.w.W V)) ≤ norm2 (partitionValue E.w.W V) * δ := by
    have h := abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (partitionValue E.w.W V)) (E.restrictedGather a (Ω * M) (lift X V)) (E.restrictedGather a N Y)
    rw [hgm.2] at h
    have hy0 : pairing2 (E.S.reduce2 (partitionValue E.w.W V)) (E.restrictedGather a N Y) = 0 := by rw [inner_comm, hSpec2_2, inner_comm, hyf]
    rw [inner_comm, ← sub_zero (pairing2 _ _), ← hy0]
    exact (le_abs_self _).trans h
  have hNegNormMulEpsLeGram : -(norm2 (partitionValue E.w.W V) * ε) ≤ pairing2 (E.ℛ.evalOrZero a (Ω * M) (lift X V)) (partitionValue E.w.W V) := by
    have hb := hPartitionMappedB.inner_box_of_compatible hkx hPartitionMappedB.compatible_left
    rw [hxf, zero_add, inner_self] at hb
    have h1 := abs_inner_sub_le_norm_mul_dist (partitionValue E.w.W V) (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V)
      (E.ℛ.evalOrZero a Ω X ⊞₂ partitionValue E.w.W V)
    have h2 := abs_inner_sub_le_norm_mul_dist (partitionValue E.w.W V) (E.ℛ.evalOrZero a (Ω * M) (lift X V))
      (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V)
    rw [dist_self_box] at h2
    have hnNonneg : 0 ≤ norm2 (partitionValue E.w.W V) := normOf_nonneg _
    have hGramLower := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ hnNonneg))).1
    have h2' := (abs_le.mp h2).1
    rw [inner_comm]
    nlinarith
  have hTransfer9 := ImportedHeightTransferSite.dist_reduce_boxAdd_sq_le E.S.res (E.ℛ.evalOrZero a (Ω * M) (lift X V)) (partitionValue E.w.W V)
  simp only [Filtration2.center2, hgm.1, hfm, neg_zero, Filtration2.translate_zero, Filtration2.inner_translate_left, mul_zero, add_zero] at hTransfer9
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have hRhoNonneg : 0 ≤ ρ := by positivity
  have hEpsLeRho : ε ≤ ρ := inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (by omega))
  have hZPowFourMulEpsEqRhoSq : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.reduce2 (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V))
      (E.restrictedGather a (Ω * M) (lift X V) ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) ≤ 2 * ρ := by
    have hDecompDist : dist (E.S.reduce2 (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V))
        (E.restrictedGather a (Ω * M) (lift X V) ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have hDeltaLeEps : δ ≤ ε := hd.trans (le_of_eq rfl)
      have hnNonneg : 0 ≤ norm2 (partitionValue E.w.W V) := normOf_nonneg _
      calc _ ≤ 2 * (norm2 (partitionValue E.w.W V) * δ + norm2 (partitionValue E.w.W V) * ε) := by
            have := hTransfer9; unfold ZeroDensityData2.restrictedGather at hGramLeNormMulDelta; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [hZPowFourMulEpsEqRhoSq]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp hDecompDist
  have hA : dist (E.restrictedGather a Ω X ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) (E.S.reduce2 (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V)) ≤ ε := by
    rw [← hSpec16, dist_comm]
    exact (E.S.res.reduceFiltration_dist_le _ _).trans hd₁
  have hC : dist (E.restrictedGather a (Ω * M) (lift X V) ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) (E.restrictedGather a N Y ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) ≤ δ := by
    have := dist_box_eq_of_compatible (E.restrictedGather a (Ω * M) (lift X V)) (E.S.reduce2 (partitionValue E.w.W V)) (E.restrictedGather a N Y) (E.S.reduce2 (partitionValue E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.restrictedGather a Ω X) (E.restrictedGather a N Y) =
      dist (E.restrictedGather a Ω X ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) (E.restrictedGather a N Y ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) :=
    (hOppositeSpec.dist_box_eq_of_compatible witness hBound2_3).symm
  have hFourRhoLeInvZPow : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have hFourLeZCube : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.hundred_le (le_self_pow₀ hOneLeZ (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hDeltaLeEps : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.restrictedGather a Ω X ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) (E.S.reduce2 (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V)) +
        dist (E.S.reduce2 (E.ℛ.evalOrZero a (Ω * M) (lift X V) ⊞₂ partitionValue E.w.W V))
          (E.restrictedGather a (Ω * M) (lift X V) ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) +
        dist (E.restrictedGather a (Ω * M) (lift X V) ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) (E.restrictedGather a N Y ⊞₂ E.S.reduce2 (partitionValue E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ZetaTheory.ZeroDensityData2.MixedRadixDescent

end
