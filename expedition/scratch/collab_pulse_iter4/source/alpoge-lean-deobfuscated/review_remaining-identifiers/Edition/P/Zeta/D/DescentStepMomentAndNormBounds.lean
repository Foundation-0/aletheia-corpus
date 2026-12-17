/- Reading edition
Establishes uniform threshold bounds for every descent step, giving zero first moments,
polynomial norm bounds, a distance bound to the basepoint, and a lower Gram bound between
the step element and the partition element.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.G.GatheredProfileGeometry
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
namespace ZetaTheory.ZeroDensityData2.DescentStep2.StepOrthogonality
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem step_moment_norm_gram_bounds : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    F.B.mean2 = 0 ∧ norm2 F.B ≤ E.Z ∧ (partitionValue E.w.W F.X.V).mean2 = 0 ∧ norm2 (partitionValue E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.nu2 F.digitPartitionSum) ImportedChain.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 F.B (partitionValue E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := norm_gather_sq_le (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have hEReg : E.withinBounds c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.depth6 := (le_max_right _ _).trans hE.1
  have hZLower := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZLower
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (le_max_right c₀ 3)).trans hE.2.1
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have hSqrtZPow : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg hZPos.le n)]
  have hPairRemainderVNondegenerate : Uniform2 (pair2 F.X.baseCoord7 F.X.V) := by
    let f : ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+ ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact Uniform2.comp F.X.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)
  have hNondegFX : Uniform2 F.X.baseCoord7 := (nondegenerate_pair_iff.mp hPairRemainderVNondegenerate).1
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
  have hmem : (F.B, F.B) ∈ gatheredPairSet E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.initialSizeParams.1, F.initialSizeParams.2.1, F.initialSizeParams.2.2.2.1,
      F.initialSizeParams.2.2.2.1, F.initialSizeParams.2.2.2.2, hNondegX, rfl⟩
  have hBFirstMoment : F.B.mean2 = 0 := (E.indep.size _ _ hmem).1.1
  have hNormBLeZ : norm2 F.B ≤ E.Z :=
    sq_le (normOf_nonneg _) hZPos.le (hc₀ E hEReg F.m (F.S.N 0) (E.weight3 F.v) (F.X.X 0) F.initialSizeParams hNondegX)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
  have hCardMulLogPLeLogZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogZLeSubOne : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZPos
  have hLogZNonneg : 0 ≤ Real.log E.Z := Real.log_nonneg hOneLeZ
  have hFSLeTop : (F.S.totalVGram : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.totalVGram ≤ F.S.N 0 := by
      rw [Local2.ModularCascade.ScaleConditions.level_zero_eq]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have hCardLogFSLe : (Fintype.card E.w.D : ℝ) * Real.log F.S.totalVGram ≤ E.Z ^ 6 := by
    have hGramPos : (0 : ℝ) < F.S.totalVGram := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.totalVGram ≤ Real.log (E.top : ℝ) := Real.log_le_log hGramPos hFSLeTop
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.totalVGram
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil hCardMulLogPLeLogZ (mul_nonneg hD0 hLogPNonneg) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left hLogZLeSubOne (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ hOneLeZ (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have hPartVFirstMoment : (partitionValue E.w.W F.X.V).mean2 = 0 := (E.w.W.degree_norm_embed (partitionPath_isAdapted hV.1)).1
  have hVn : norm2 (partitionValue E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : norm2 (partitionValue E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.norm_partition_element_comp_le_sqrt E.w hV id hCardLogFSLe
    rwa [hSqrtZPow] at h
  have hCardDLeZ : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.primeBound) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have hCardLogOmegaLe : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have hOneLeOmega : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hOneLeUps : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hOmegaLeTwoExp : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) hOneLeUps) F.omegaUpsilonLe
    have hLogOmegaLe : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) hOmegaLeTwoExp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hLogOmegaNonneg : 0 ≤ Real.log F.S.Ω := Real.log_nonneg hOneLeOmega
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul hCardDLeZ hLogOmegaLe hLogOmegaNonneg hZPos.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right hZLower (pow_nonneg hZPos.le 3)]
  have hPartNormLeZSq : ∀ j, norm2 (partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7)) ≤ E.Z ^ 2 := fun j => by
    have h : norm2 (partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7)) ≤ √(E.Z ^ (2 * 2)) :=
      ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.norm_partition_element_comp_le_sqrt E.w hNondegFX
        (fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (lift2 (E.w.galoisConjugateBasis 1) x)) hCardLogOmegaLe
    rwa [hSqrtZPow] at h
  have hSigmaZeroNonneg : 0 ≤ F.σ 0 := by
    have h := F.hAnti2 (Nat.zero_le F.r)
    rw [F.shift_zero6 F.r le_rfl] at h
    exact h
  have hPi : norm2 (E.piSuffixProd F.σ F.r F.X.baseCoord7) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold ZeroDensityData2.piSuffixProd
    refine (ZeroEstimates.Field.Quantitative2.LowerBound.ExpansionBounds3.norm_from_zero_finset_box_sum_le_sum _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.shift_zero6 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, norm2 ((F.σ j - F.σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.hAnti2 (Nat.le_succ j))
          rw [MetricCone.normOf_smul, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (hPartNormLeZSq j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have hFNormBound : norm2 F.digitPartitionSum ≤ E.g.β * E.Z ^ 6 := by
    have h1 : norm2 F.digitPartitionSum ≤ norm2 (E.piSuffixProd F.σ F.r F.X.baseCoord7) + norm2 ((F.σ 0).toNNReal • partitionValue E.w.W F.X.V) :=
      AuxiliaryTheory.PrimeCoordinates.EventMeasure.norm_box_le_add (E.piSuffixProd F.σ F.r F.X.baseCoord7) ((F.σ 0).toNNReal • partitionValue E.w.W F.X.V)
    rw [MetricCone.normOf_smul, Real.coe_toNNReal _ hSigmaZeroNonneg] at h1
    have hFAtZero := F.sigma_le 0
    have hZSqLeZCube : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hZSqLeZCube hSigmaZeroNonneg, mul_le_mul_of_nonneg_right hFAtZero (pow_nonneg hZPos.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have hZPowSixSplit : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, hZPowSixSplit]
      apply mul_le_mul_of_nonneg_left _ hBetaPos.le
      nlinarith [pow_pos hZPos 4]
    linarith [mul_le_mul_of_nonneg_left hVn hSigmaZeroNonneg]
  have hno : dist (E.S.stageFactor.nu2 F.digitPartitionSum) ImportedChain.o ≤ norm2 F.digitPartitionSum := by
    have h1 := (E.S.stageFactor.center_properties F.digitPartitionSum 0).1
    rw [E.S.stageFactor.center_zero] at h1
    exact h1.trans (Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one _ _)
  have hZSixLeTSq : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg hZPos.le 3) hZT 2
  have hEntropyVLeTSq : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hZeroSpec : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 F.B (partitionValue E.w.W F.X.V) :=
    ZetaTheory.RealizationSystem.gram_partition_lower_bound E.ℛ hc1 hZeroSpec F.initialSizeParams.2.2.2.2 hNondegX hV.1 hEntropyVLeTSq
  exact ⟨hBFirstMoment, hNormBLeZ, hPartVFirstMoment, hVn, hno.trans hFNormBound, hip⟩

end ZetaTheory.ZeroDensityData2.DescentStep2.StepOrthogonality

end
