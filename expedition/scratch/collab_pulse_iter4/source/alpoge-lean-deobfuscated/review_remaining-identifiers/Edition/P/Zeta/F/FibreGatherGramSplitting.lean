/- Reading edition
Combines the grid box distance bound with entropy estimates to show the gram pairing of
the gathered fibre sum against the reduced pair partition is at most the entropy budget
plus Z⁻ᵏ.
-/

module

public import P.Zeta.F.FibrewiseDepthAggregation
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.C.CoprimeModulusSplitting
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.I.IndependentBoxSumGramAdditivity
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.G.GramBoundAgainstStabilizerFixedElements
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
public import P.PrimeCoordinates.B.BoxSumAndIndependenceToolkit
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.FibreGatherEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ f : κ → ZeroDensityData2.DepthProfile L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.classMass (ZeroDensityData2.fibreDepthSum matrixBlock f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.AdmissibleModulus m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      pairing2 (E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints) (E.reducedPairPartition matrixBlock N X blockPoints) ≤ E.entropyBudget κ q + (E.Z ^ k)⁻¹ := by
  intro integerShift k
  obtain ⟨k', c₁, h₁⟩ := ZeroDensityData2.gram_le_of_fixed_and_approx_reduction (L := L) integerShift k
  obtain ⟨c₂, h₂⟩ := ZeroDensityData2.weight_stability_of_level_bound hH k'
  obtain ⟨c₃, h₃⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) integerShift
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF f hf hd r N ht hr hS hq hN
  have hWithinFirst : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinSecond : E.withinBounds c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hWithinThird : E.withinBounds c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF).1
  obtain ⟨hm1, hMoment, -, hIndexCard, -, -, hMomentAux, -, hPrimeAux, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast hMoment.trans E.hZLeNPrime
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hNNeZero : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨hNNeZero⟩
  set T : SampleDomain → ι → ResidueVector E.w.D q' := fun o b => blockPoints b o with hTEq4
  set T' : SampleDomain → κ → ResidueVector E.w.D q := fun o k => E.shiftByLift matrixBlock X blockPoints k o with hTPrimeDef
  set V : SampleDomain → ι → ResidueVector E.w.D N := fun o b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o) with hVDef
  have hUp : Uniform2 (pair2 T T') := hU
  have hUT : Uniform2 T := Uniform2.toPaired hUp
  have hUT' : Uniform2 T' := Uniform2.snd hUp
  have hEachNondeg : ∀ b, Uniform2 (blockPoints b) := fun b => Uniform2.one2 hUT b
  have hRankEstimate := CoprimeSplitting.nondegenerate_companion_reduce E blockPoints hUT r N hq hN
  have hUV : Uniform2 V := Uniform2.snd hRankEstimate
  have hCompatVT : determinedBy V T := by
    intro ω ω' h
    funext b
    have hb : blockPoints b ω = blockPoints b ω' := congrFun h b
    simp only [hVDef]
    change coordReduce (E.w.galoisConjugateBasis 1) N (lift2 (E.w.galoisConjugateBasis 1) (blockPoints b ω)) = coordReduce (E.w.galoisConjugateBasis 1) N (lift2 (E.w.galoisConjugateBasis 1) (blockPoints b ω'))
    rw [hb]
  set G : ι → ZeroDensityData2.DepthProfile L := fun b => ZeroDensityData2.fibreDepthSum matrixBlock f b with hGEq2
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => matrixBlock k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => matrixBlock k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, hUnique⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk hkNe => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm hkNe) (e2.trans e1.symm) τ j hUnique
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have hSizeParamsG : ∀ b, E.SizeParams m (E.weightLevelSet (G b)) q' := fun b => E.size_params_of_level_bound (G b) (hG b) hm1 hmn hMoment hPrimeAux
  have hLevelBoundG : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, (hSizeParamsG b).2.2.2.1⟩
  have hWeightEqLevel : ∀ b, E.weight3 (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.weightLevelSet (G b) := by
    intro b
    funext τ k μ
    simp only [ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hLevelSpecG : ∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (E.weightLevelSet (G b)) := by
    intro b
    have h := h₂ E hWithinSecond m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 hMoment hmn hr (hG b)
      (by rw [hWeightEqLevel]; exact (hSizeParamsG b).2.2.2.1) (by rw [hWeightEqLevel]; intro _ _ _; exact le_rfl) (ht b)
    rwa [hWeightEqLevel] at h
  have hTermFixed : ∀ b, Invariant2 T (E.ℛ.evalOrZero (E.weightLevelSet (G b)) q' (blockPoints b)) := by
    intro b g hg
    refine E.ℛ.fix (blockPoints b) (hLevelBoundG b) hPrimeAux (hEachNondeg b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have hSumFixed : Invariant2 T (E.fibreGatherSum matrixBlock f q' blockPoints) := (stabilizer_fixed_closed_subcone T).1.coneSum fun b _ => hTermFixed b
  have hExtProp := ZeroEstimates.Field.Ext.polar_weighted_box E.w.toExt
  have hFixedPolarTangent : IsBoxCone {x : E.w.W.M.F | InFixedPolar x} := ⟨by
      have h0 := polar_partitionElement (W := E.w.W) (Loc.of_determined hUT'.1 (Z' := fun _ : SampleDomain => ()) (fun _ _ _ => rfl))
      rwa [partitionElement_const] at h0, fun c x hx => hExtProp.2.2 c x hx, fun x hx y hy => hExtProp.2.1 x y hx hy⟩
  have hSumInFixedPolar : InFixedPolar (E.fibreGatherSum matrixBlock f q' blockPoints) :=
    hFixedPolarTangent.coneSum fun b _ => E.ℛ.outputNode (blockPoints b) (hLevelBoundG b) hPrimeAux (hEachNondeg b)
  have hXFixed : Invariant2 T' (E.shiftedPartition2 matrixBlock X blockPoints) := partitionElement_fixedByStabilizer hUT'.1
  have hAN : InFixedPolar (E.shiftedPartition2 matrixBlock X blockPoints) := polar_partitionElement hUT'.1
  have hVFixed : Invariant2 T (partitionValue E.w.W V) := Invariant2.mono (partitionElement_fixedByStabilizer hUV.1) hCompatVT
  have hVInFixedPolar : InFixedPolar (partitionValue E.w.W V) := polar_partitionElement hUV.1
  have hIndepVT : AuxiliaryTheory.PrimeCoordinates.Indep V T' := (Uniform2.linear_independent_of_cover hUp).mono hCompatVT (fun _ _ h => h)
  have hDecompEq : E.reducedPairPartition matrixBlock N X blockPoints = partitionValue E.w.W V ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints := (partitionElement_pair_of_indep (W := E.w.W) hIndepVT).1
  have hsplit := ZetaTheory.PairedSumDecoupling.fixed_box_of_eqv E.w hUp hSumFixed hVFixed hXFixed hXFixed hSumInFixedPolar hVInFixedPolar hAN hAN
  have hnA : pairing2 (E.shiftedPartition2 matrixBlock X blockPoints) (E.shiftedPartition2 matrixBlock X blockPoints) = E.entropyBudget κ q := by
    rw [inner_self, show E.shiftedPartition2 matrixBlock X blockPoints = partitionValue E.w.W T' from rfl, ZeroDensityData2.norm_partition_sq_eq_log_card E T' hUT',
      ZeroDensityData2.entropyBudget, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hLogCardLeZKappa : Real.log (Fintype.card (ι → ResidueVector E.w.D N)) ≤ E.Z ^ integerShift := by
    refine le_trans ?_ hMomentAux
    rw [ZeroDensityData2.entropyBudget, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have hNLeQ : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hNNeZero
    gcongr
  have hVBoundLeZKappa : norm2 (partitionValue E.w.W V) ≤ E.Z ^ integerShift := by
    have h2 := ZeroDensityData2.norm_partition_sq_eq_log_card E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ integerShift := one_le_pow₀ hOneLeZ
    have h0 := normOf_nonneg (partitionValue E.w.W V)
    nlinarith
  have hVProp : E.IsFlatAt (partitionValue E.w.W V) := by
    have h := h₃ E hWithinThird (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → ResidueVector E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hOneLeZ)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => hLogCardLeZKappa) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have hStepInput := h₁ E hWithinFirst (ν := ι) m r (fun b => E.weightLevelSet (G b)) (fun _ => q') blockPoints (fun b => E.upper_companion r (blockPoints b)) V
    (partitionValue E.w.W V) hIndexCard hMoment hr hSizeParamsG hLevelSpecG (fun _ => hS) hUT hRankEstimate
    (fun b => by rw [TowerApproximation.prob_eq_zero_of_impossible (fun o h => h rfl)]; linarith [E.sc.tauPos]) hVProp hVBoundLeZKappa
    (partitionElement_fixedByStabilizer hUV.1)
  have hResProp := E.S.res.inner_le_inner_reduce (E.fibreGatherSum matrixBlock f q' blockPoints) (partitionValue E.w.W V)
  rw [hDecompEq, hsplit.2, hnA]
  have : pairing2 (E.fibreGatherSum matrixBlock f q' blockPoints) (partitionValue E.w.W V) ≤ (E.Z ^ k)⁻¹ := hResProp.trans hStepInput
  linarith

end ZetaTheory.FibreGatherEstimates

end
