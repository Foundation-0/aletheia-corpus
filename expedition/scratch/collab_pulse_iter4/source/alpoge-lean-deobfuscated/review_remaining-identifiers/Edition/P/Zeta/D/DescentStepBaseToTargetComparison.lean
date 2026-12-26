/- Reading edition
Expresses the Galois integer lift of the zeroth sample as the digits lift plus an Ω-scaled
residue lift, and compares the pairings of the two partition-augmented elements up to
inverse-power error.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.A.AffineLiftPartitionStability
public import P.ZeroEstimates.P.PartitionNormAndGramCompare
public import P.ZeroEstimates.M.MixedRowDistanceAndEntropyBounds
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_lift_zero_eq_digits_add_V (E : ZeroDensityData2 L) (F : E.DescentStepData) (o : SampleDomain) :
    E.w.galoisIntegerLift 1 (F.X.X 0) o = 1 * E.w.galoisIntegerLift 1 F.X.baseCoord7 o + (F.S.Ω : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (F.X.V o) := by
  have hXZeroValDecomp : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.baseCoord7 o c).val : ℤ) := by
    intro c
    have hU10 : (F.X.baseCoord7 o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.totalVGram := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.baseCoord7 o c).val < F.S.N 0 := by
      rw [Local2.ModularCascade.ScaleConditions.level_zero_eq]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.baseCoord7 o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [Local2.ModularCascade.Construction3.X, Local2.ModularCascade.Construction3.baseVal3, Local2.ModularCascade.Construction3.T,
        Local2.ModularCascade.alternatingSign]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.galoisConjugateBasis 1 c) =
    1 * (∑ c, (((F.X.baseCoord7 o c).val : ℕ) : ℤ) • E.w.galoisConjugateBasis 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.galoisConjugateBasis 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hXZeroValDecomp c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem pairing_base_le_target_with_partition (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b (F.B ⊞₂ partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) ≤
        E.S.b (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hPairRemainderVNondegenerate : Uniform2 (pair2 F.X.baseCoord7 F.X.V) := by
    let f : ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+ ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact Uniform2.comp F.X.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)
  have hU10 : Uniform2 F.X.baseCoord7 := (nondegenerate_pair_iff.mp hPairRemainderVNondegenerate).1
  have hV : Uniform2 F.X.V := (nondegenerate_pair_iff.mp hPairRemainderVNondegenerate).2.1
  have hNondegX : Uniform2 (F.X.X 0) := by
    have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → ResidueVector E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+
        ResidueVector E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact Uniform2.comp h (uniform_fibers_surjective_add_hom g hg)
  have hFinalComponent := F.initialSizeParams.2.2.2.2
  have hSecondCondition := F.sizeParams.2.2.2.2
  have hCardMulLogGramLeT : (Fintype.card E.w.D : ℝ) * Real.log F.S.totalVGram ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hFinalComponent.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [Local2.ModularCascade.ScaleConditions.level_zero_eq]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have hEntropyVLeTSq : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hZeroSpec : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hpr : prob (fun o => E.w.galoisIntegerLift 1 (F.X.X 0) o ≠
      1 * E.w.galoisIntegerLift 1 F.X.baseCoord7 o + (F.S.Ω : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.galoisIntegerLift 1 (F.X.X 0) o ≠
        1 * E.w.galoisIntegerLift 1 F.X.baseCoord7 o + (F.S.Ω : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [galois_lift_zero_eq_digits_add_V E F o]; simp
    rw [h0]
    have hp0 : prob (fun _ : SampleDomain => False) = 0 := by simp [prob]
    rw [hp0]
    exact div_nonneg E.sc.tauPos.le (by norm_num)
  have hd : dist (F.B ⊞₂ partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    ZetaTheory.RealizationSystem.dist_shift_box_add_partition_le E.ℛ hc1 hZeroSpec hSecondCondition hFinalComponent hPairRemainderVNondegenerate hNondegX hEntropyVLeTSq 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) v) hpr
  have hvol : E.S.stageFactor.volume3 (E.S.stageFactor.nu2 F.digitPartitionSum) = 0 := (E.S.stageFactor.center_properties F.digitPartitionSum F.digitPartitionSum).2.1
  have hlip := (E.S.stageFactor.center_properties (F.B ⊞₂ partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V)).2.2.2.2
    (E.S.stageFactor.nu2 F.digitPartitionSum) ImportedChain.o hvol E.S.stageFactor.height_origin
  rw [E.S.stageFactor.busemann_origin, E.S.stageFactor.busemann_origin, sub_self, sub_zero] at hlip
  have hno : dist (E.S.stageFactor.nu2 F.digitPartitionSum) ImportedChain.o ≤ norm2 F.digitPartitionSum := by
    have h1 := (E.S.stageFactor.center_properties F.digitPartitionSum 0).1
    rw [E.S.stageFactor.center_zero] at h1
    exact h1.trans (Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one _ _)
  have hBoxPartitionVDist := Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one (F.B ⊞₂ partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V)
  have key : E.S.stageFactor.b (F.B ⊞₂ partitionValue E.w.W F.X.V) (E.S.stageFactor.nu2 F.digitPartitionSum) -
      E.S.stageFactor.b (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) (E.S.stageFactor.nu2 F.digitPartitionSum) ≤
      dist (F.B ⊞₂ partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) * norm2 F.digitPartitionSum :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul hBoxPartitionVDist hno dist_nonneg (dist_nonneg.trans hBoxPartitionVDist)))
  have hSigmaZeroNonneg : 0 ≤ F.σ 0 := by
    have h := F.hAnti2 (Nat.zero_le F.r)
    rw [F.shift_zero6 F.r le_rfl] at h
    exact h
  have hPartitionNormLeSqrtT : ∀ j, norm2 (partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7)) ≤ √E.sc.T := fun j =>
    ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.norm_partition_element_comp_le_sqrt E.w hU10
      (fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (lift2 (E.w.galoisConjugateBasis 1) x)) hSecondCondition.2
  have hPi : norm2 (E.piSuffixProd F.σ F.r F.X.baseCoord7) ≤ F.σ 0 * √E.sc.T := by
    unfold ZeroDensityData2.piSuffixProd
    refine (ZeroEstimates.Field.Quantitative2.LowerBound.ExpansionBounds3.norm_from_zero_finset_box_sum_le_sum _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.shift_zero6 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, norm2 ((F.σ j - F.σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.hAnti2 (Nat.le_succ j))
          rw [MetricCone.normOf_smul, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (hPartitionNormLeSqrtT j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq hTPos.le
  have hNormLeTwoBetaZT : norm2 F.digitPartitionSum ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : norm2 (partitionValue E.w.W F.X.V) ≤ √E.sc.T := ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.norm_partition_element_comp_le_sqrt E.w hV id hCardMulLogGramLeT
    have h1 : norm2 F.digitPartitionSum ≤ norm2 (E.piSuffixProd F.σ F.r F.X.baseCoord7) + norm2 ((F.σ 0).toNNReal • partitionValue E.w.W F.X.V) :=
      AuxiliaryTheory.PrimeCoordinates.EventMeasure.norm_box_le_add (E.piSuffixProd F.σ F.r F.X.baseCoord7) ((F.σ 0).toNNReal • partitionValue E.w.W F.X.V)
    rw [MetricCone.normOf_smul, Real.coe_toNNReal _ hSigmaZeroNonneg] at h1
    have hAtZero := F.sigma_le 0
    have hSqrtTNonneg := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn hSigmaZeroNonneg, mul_le_mul_of_nonneg_right hAtZero hSqrtTNonneg,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hBetaPos.le hZPos.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.width_params_exist.1.1.1 (inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hcR))
  have hEMulTPowLeOne : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg hTPos.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos hTPos _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have hZPowPos : 0 < E.Z ^ k := pow_pos hZPos k
  have hZPowMulZLeT : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ ≤ E.sc.T := hZT
  have hTwoTFourthLeTPow : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos hTPos 4, E.sc.hundred_le_T]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ hOneLeT (by omega)
  have hBoxDistMulNormUpper : dist (F.B ⊞₂ partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) * norm2 F.digitPartitionSum ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ partitionValue E.w.W F.X.V) (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) * norm2 F.digitPartitionSum ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd hNormLeTwoBetaZT (normOf_nonneg _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left hZPowMulZLeT (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hTPos.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left hTwoTFourthLeTPow he0
        _ ≤ 1 := hEMulTPowLeOne
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 hBetaPos.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ hZPowPos]
    exact (mul_le_mul_of_nonneg_right h1 hZPowPos.le).trans h2
  show E.S.stageFactor.b (F.B ⊞₂ partitionValue E.w.W F.X.V) (E.S.stageFactor.nu2 F.digitPartitionSum) ≤
    E.S.stageFactor.b (F.gatheredWeight ⊞₂ partitionValue E.w.W F.X.V) (E.S.stageFactor.nu2 F.digitPartitionSum) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, hBoxDistMulNormUpper]

end ZetaTheory.ZeroDensityData2.DescentStep2

end
