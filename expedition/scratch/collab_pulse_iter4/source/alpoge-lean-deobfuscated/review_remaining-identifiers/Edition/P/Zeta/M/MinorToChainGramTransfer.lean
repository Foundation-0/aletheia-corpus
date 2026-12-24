/- Reading edition
Combines reflection distance, renaming invariance, box-sum norm, and parameter bounds to
transfer a Gram lower bound from the reflected gathered minor sum to the reflected
gathered chain sum with a renamed head row.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.R.RectangleBoundFromProfilePerturbation
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.G.GramMetricPerturbationBounds
public import P.ZeroEstimates.T.TransvectionRenamingSymmetry
public import P.ZeroEstimates.C.ConeSumReindexingAndCentering
public import P.ZeroEstimates.C.ChainBlockProjectionProperties
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.ZeroEstimates.S.ScaleNonnegativityAndAdmissibleMono
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds.MinorToChainHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gluingChainConditions_of_le {w : Quantitative2.Setup2 L} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet} {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {p₀ : Place2 L}
    {component2 : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : GluingChainConditions w G c' sc g p₀ component2) : GluingChainConditions w G c sc g p₀ component2 := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  obtain ⟨⟨⟨⟨he, hInvBetaLeTau⟩, hW⟩, hW2⟩, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth, hAux⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have hOneLeBetaT6 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, hInvBetaLeTau⟩, GridParameters.antitone_exponent2 hW hT hc⟩, ZeroEstimates.Field.Quantitative2.Setup2.HasWitnessAtScale.antitone_exponent2 w hW2 hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) h6, h7, hAuxBound, ?_, hAux⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT6 hc) (pow_nonneg sc.hYNonneg3 _)) hGrowth

theorem dist_sq_mapRefl_le_of_dist_nu {h : LocalExpansionData L} {cp : PermutingSymmetry h.toExt} {p : Place2 L} (S : ImportedHeightTransferSite h cp p) {y y' : h.W.M.F}
    (hy : y.mean2 = 0) (hy' : y'.mean2 = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.nu2 (t₀ • y)) (S.nu2 (t₀ • y')) ≤ w) :
    dist (S.reduce2 y) (S.reduce2 y') ^ 2 ≤ (norm2 y + norm2 y') * (w + 2) / t₀ := by
  have h1 := ZetaTheory.ImportedHeightTransferSite.dist_reduce_filtration_sq_le S.res hy hy' ht hw
  have h2 := ZetaTheory.ImportedHeightTransferSite.dist_reduce_filtration_sq_le S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.reduce2 y) (S.reduce2 y') = dist (S.reduce2 y') (S.reduce2 y) := dist_comm _ _
  have e : (norm2 y + norm2 y') * (w + 2) / (t₀ : ℝ) =
      (2 * norm2 y * (w + 2) / t₀ + 2 * norm2 y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.reduce2 y) (S.reduce2 y') ^ 2 ≤ norm2 y' ^ 2 - norm2 y ^ 2 + 2 * norm2 y * (w + 2) / t₀ at h1
  change dist (S.reduce2 y') (S.reduce2 y) ^ 2 ≤ norm2 y ^ 2 - norm2 y' ^ 2 + 2 * norm2 y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem gram_inv_smul_left {X : Type} [MetricSpace X] [MetricCone X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] (g : RenamingGroup)
    (a b : X) (ha : norm2 (g⁻¹ • a) = norm2 a) (hb : norm2 (g • b) = norm2 b) : pairing2 (g⁻¹ • a) b = pairing2 a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold pairing2; rw [ha, hb, hd]

theorem ratio_bound_le_inv_pow_sq (k : ℕ) {Z T n e β x x' w : ℝ} (hDataZ : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (hnNonneg : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (hXNonneg5 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have hOneLeZ : (1 : ℝ) ≤ Z := by linarith
  have hZPos : (0 : ℝ) < Z := by linarith
  have hTPos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hBetaPos5 : 0 < β := lt_of_lt_of_le hTPos hβ
  have hOneLeZCube : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ hOneLeZ
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ hBetaPos5 hTPos]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw hTPos.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ hTPos.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ hTPos).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hnNonneg hBetaPos5.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn hBetaPos5.le
    have h6 : β ≤ Z ^ 3 * β := le_mul_of_one_le_left hBetaPos5.le hOneLeZCube
    nlinarith
  have hZCubeLower : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) hDataZ 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) hBetaPos5.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ hTPos, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right hZCubeLower (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem gram_error_bound_le_third_inv_pow (k : ℕ) {Z δ a b : ℝ} (hDataZ : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (hNonneg6 : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have hOneLeZ : (1 : ℝ) ≤ Z := by linarith
  have hZPos : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with hWitness
  have hu0 : 0 < u := by positivity
  have hVPos : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hUV2 : u * v ≤ 1 := mul_le_one₀ hu1 hVPos.le hv1
  have hZLeZFour : Z ≤ Z ^ 4 := le_self_pow₀ hOneLeZ (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) hZLeZFour
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have hVZFive : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have hVZFour : v * Z ^ 4 * Z = 1 := by rw [← hVZFive]; ring
  have hVZNonneg : 0 ≤ v * Z ^ 4 := by positivity
  have hVZSmall : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg hVZNonneg (sub_nonneg.2 hDataZ)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left hVZSmall (by positivity)
    _ ≤ u / 3 := by linarith

end ZetaTheory.GluedChainBounds.MinorToChainHelpers

namespace ZetaTheory.GluedChainBounds.MinorToChainHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_sq_le_sq_of_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem normFromZero_finsetBoxSum_le2 {E : ZeroDensityData2 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.normFromZero_boxAdd_le _ _).trans (add_le_add le_rfl ih)

theorem normFromZero_range_boxSum_le {E : ZeroDensityData2 L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, norm2 (u k) ≤ Z) : norm2 (coneSum (Finset.range n) u) ≤ n * Z := by
  refine (normFromZero_finsetBoxSum_le2 _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => norm2 (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem normFromZero_smul_mapRefl (E : ZeroDensityData2 L) (g : RenamingGroup) (x : E.w.W.M.F) : norm2 (g • E.S.reduce2 x) = norm2 (E.S.reduce2 x) := by
  rw [← ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming (S := E.S) g x, ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict, ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict,
    ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.Gluing2.normFromZero_smul_eq]

end ZetaTheory.GluedChainBounds.MinorToChainHelpers

namespace ZetaTheory.GluedChainBounds.Construction21
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_minor_to_chain_transfer (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r F → ∀ hExtension6 : ℕ, cF ≤ hExtension6 → ∀ (K : GluedChainSetup E m r F hExtension6) (j : Fin 2),
      pairing2 (E.S.reduce2 (gatheredMinorSum E.ℛ K.G K.C.weight3)) (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ pairing2 (E.S.reduce2 (gatheredChainSum E.ℛ K.G K.C.weight3)) (K.g j • (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.SmallDigitFold.exists_rectangle_perturbation_bound hH
  obtain ⟨cBound, hb⟩ := ZetaTheory.SmallDigitFold.chain_endpoint_dist_le (L := L) c₀
  obtain ⟨cs, hs⟩ := ZetaTheory.SmallDigitFold.chain_action_dist_le (L := L) c₀
  obtain ⟨cn, hn⟩ := ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨max cn (2 * k + 20), max cBound cs, ?_⟩
  intro E hE m r F hm1 hmPos hmn hr1 hrUpper hch hExtension6 hcF K j
  have hFirst := hn E (hE.mono (le_max_left _ _))
  have hSecond := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := hSecond.2.1
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) ≤ E.Z := by linarith
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBetaT6 : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
    exact (le_self_pow₀ hOneLeT (by omega)).trans E.width_params_exist.1.2.2.2.1
  have hBetaPos5 : 0 < E.g.β := E.g.betaPos
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact hrUpper
  have hnNonneg : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have hWeights : ∀ i ≤ K.G.n, GaloisWeightFamily.On2 E.g m (K.C.weight3 i) := by
    intro i hi
    rw [K.weightEq i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact ZetaTheory.BandProfile.boundedProfile_on_of_admissible E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.evalOrZero (K.C.weight3 (K.G.n - i)) (K.G.stepModulus i) (K.G.X i)).mean2 = 0 ∧
      norm2 (E.ℛ.evalOrZero (K.C.weight3 (K.G.n - i)) (K.G.stepModulus i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := ZeroEstimates.Field.ChainGluingData.LiftCoords.DigitShift2.nondegenerate_coord6 K.G hi
    have ht := K.pairModel_property (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨InFixedPolar.mean2 (E.ℛ.outputNode _ ht ha hu), MinorToChainHelpers.le_of_sq_le_sq_of_nonneg (normOf_nonneg _) hZPos ?_⟩
    exact hFirst m _ _ _ ⟨hm1, hmn, hmPos, hWeights _ (Nat.sub_le _ _), ha⟩ hu
  have hStepBound : ∀ i < K.G.n, (E.ℛ.evalOrZero (K.C.weight3 (K.G.n - i)) (K.G.M i)
      (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M i) (K.G.largeRecursionAtLevel i ω))).mean2 = 0 ∧
      norm2 (E.ℛ.evalOrZero (K.C.weight3 (K.G.n - i)) (K.G.M i) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M i) (K.G.largeRecursionAtLevel i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.reduce_level_nondegenerate hi.le
    have ht := K.pairModel_property (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨InFixedPolar.mean2 (E.ℛ.outputNode _ ht ha hu), MinorToChainHelpers.le_of_sq_le_sq_of_nonneg (normOf_nonneg _) hZPos ?_⟩
    exact hFirst m _ _ _ ⟨hm1, hmn, hmPos, hWeights _ (Nat.sub_le _ _), ha⟩ hu
  set X := gatheredChainSum E.ℛ K.G K.C.weight3 with hXDef5
  set chainProduct := gatheredMinorSum E.ℛ K.G K.C.weight3 with hSumEq17
  set initialRows := E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) with hy0
  have hXZero : X.mean2 = 0 := ZeroEstimates.Field.Quantitative2.Setup2.firstMoment_boxSum_eq_zero E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : chainProduct.mean2 = 0 := ZeroEstimates.Field.Quantitative2.Setup2.firstMoment_boxSum_eq_zero E.w _ _ fun i hi => (hStepBound i (Finset.mem_range.mp hi)).1
  have hNormX : norm2 X ≤ E.Z ^ 4 := by
    refine (MinorToChainHelpers.normFromZero_range_boxSum_le (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr hZPos
      _ = E.Z ^ 4 := by ring
  have hNormTorsion : norm2 chainProduct ≤ E.Z ^ 4 := by
    refine (MinorToChainHelpers.normFromZero_range_boxSum_le (E := E) _ _ fun i hi => (hStepBound i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr hZPos
      _ = E.Z ^ 4 := by ring
  have hUnitNorm : norm2 initialRows ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.reduce_level_nondegenerate (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, ZeroDensityData2.restrictedGather, ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict]
    refine MinorToChainHelpers.le_of_sq_le_sq_of_nonneg (normOf_nonneg _) hZPos ?_
    exact hFirst m _ _ _ ⟨hm1, hmn, hmPos, ZetaTheory.BandProfile.boundedProfile_on_of_admissible E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := MinorToChainHelpers.gluingChainConditions_of_le (le_trans (le_max_left _ _) hcF) K.admissibleScale_weightTarget
  have hEstimateAux := MinorToChainHelpers.gluingChainConditions_of_le (le_trans (le_max_right _ _) hcF) K.admissibleScale_weightTarget
  have hBound := hb E.w E.cp E.p E.S E.sc E.g K.component2 K.G m K.C E.depth6 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.pairModel_property K.adm
  have hSecondBound := hs E.w E.cp E.p E.S E.sc E.g K.component2 K.G m K.C E.depth6 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hEstimateAux
    K.pairModel_property K.adm (K.G.modulus5 j.1) (Or.inr ⟨j.1, by rw [K.hNTwo]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have hBetaPos : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 hBetaPos5
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ hBetaPos5.le
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.power_bound
  have hErrNonneg : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have hDeltaNonneg : 0 ≤ δ := by positivity
  have hDistLe : dist (E.S.reduce2 X) (E.S.reduce2 chainProduct) ≤ δ := by
    have h := MinorToChainHelpers.dist_sq_mapRefl_le_of_dist_nu E.S hXZero hB0 hBetaPos (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact hBound)
    rw [hc0] at h
    refine MinorToChainHelpers.le_of_sq_le_sq_of_nonneg dist_nonneg hDeltaNonneg (h.trans ?_)
    refine MinorToChainHelpers.ratio_bound_le_inv_pow_sq k hDataZ hZT hnNonneg hnr he0 he1 hOneLeBetaT6 (normOf_nonneg _) hNormX (normOf_nonneg _) hNormTorsion (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have hDistAct : dist (E.S.reduce2 (K.g j • X)) (E.S.reduce2 X) ≤ δ := by
    have hm' : (K.g j • X).mean2 = 0 := (E.w.W.degree_actOn (K.g j) X).trans hXZero
    have h := MinorToChainHelpers.dist_sq_mapRefl_le_of_dist_nu E.S hm' hXZero hBetaPos hSecondBound
    rw [hc0, ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.Gluing2.normFromZero_smul_eq] at h
    refine MinorToChainHelpers.le_of_sq_le_sq_of_nonneg dist_nonneg hDeltaNonneg (h.trans ?_)
    exact MinorToChainHelpers.ratio_bound_le_inv_pow_sq k hDataZ hZT hnNonneg hnr he0 he1 hOneLeBetaT6 (normOf_nonneg _) hNormX (normOf_nonneg _) hNormX hErrNonneg le_rfl
  have hΦ : dist (E.S.reduce2 chainProduct) ((K.g j)⁻¹ • E.S.reduce2 X) ≤ 2 * δ := by
    have e1 : dist (E.S.reduce2 X) ((K.g j)⁻¹ • E.S.reduce2 X) = dist (E.S.reduce2 (K.g j • X)) (E.S.reduce2 X) := by
      rw [← dist_smul (K.g j) (E.S.reduce2 X) ((K.g j)⁻¹ • E.S.reduce2 X), smul_inv_smul,
        ZetaTheory.ImportedHeightTransferSite.reduction_smul_renaming (S := E.S)]
    calc dist (E.S.reduce2 chainProduct) ((K.g j)⁻¹ • E.S.reduce2 X)
        ≤ dist (E.S.reduce2 chainProduct) (E.S.reduce2 X) + dist (E.S.reduce2 X) ((K.g j)⁻¹ • E.S.reduce2 X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add hDistLe hDistAct
      _ = 2 * δ := by ring
  have hip := gram_lower_bound_of_dist_both (Φ := (K.g j)⁻¹ • E.S.reduce2 X) (Φ' := E.S.reduce2 chainProduct) (y := initialRows) (y' := initialRows) (δ₂ := 0)
    (G := pairing2 (E.S.reduce2 chainProduct) initialRows) (ε := 0) hΦ (by simp) (by simp)
  have heq : pairing2 ((K.g j)⁻¹ • E.S.reduce2 X) initialRows = pairing2 (E.S.reduce2 X) (K.g j • initialRows) :=
    MinorToChainHelpers.gram_inv_smul_left (K.g j) _ _ (MinorToChainHelpers.normFromZero_smul_mapRefl E _ _) (MinorToChainHelpers.normFromZero_smul_mapRefl E _ _)
  have hFinal := MinorToChainHelpers.gram_error_bound_le_third_inv_pow k (a := norm2 initialRows) (b := norm2 (E.S.reduce2 chainProduct)) hDataZ hδ (normOf_nonneg initialRows) hUnitNorm (normOf_nonneg _)
    (by rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict]; exact hNormTorsion)
  rw [heq] at hip
  linarith [hip, hFinal]

end ZetaTheory.GluedChainBounds.Construction21

end
