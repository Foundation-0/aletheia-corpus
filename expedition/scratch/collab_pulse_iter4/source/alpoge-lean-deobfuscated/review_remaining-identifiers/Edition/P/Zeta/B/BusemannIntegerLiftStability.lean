/- Reading edition
Bounds the metric distance between low-digit weighted box sums via conditional entropy
from integer-lift disagreement probability, then deduces Busemann stability under
replacing a nondegenerate map by a closely agreeing one.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.M.ModularCascadeMainProperties
public import P.Zeta.G.GatheredPointLiftStability
public import P.Zeta.S.SingleGatheredTermStripBound
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError
public import P.ZeroEstimates.P.PartitionNormAndGramCompare
public import P.ZeroEstimates.E.EquivariantKernelNormBounds
public import P.ZeroEstimates.B.BoxSumNormAndZeroProfilePairing
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.BusemannLiftStability
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_finset_box_sum_le3 {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact key _

theorem sum_to_nnreal_sub_succ_le {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem norm_piSuffixProd_le (E : ZeroDensityData2 L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector E.w.D q} (hX : Uniform2 X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : IsAdmissibleExtension E.w E.sc m q) :
    norm2 (E.piSuffixProd σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold ZeroDensityData2.piSuffixProd
  refine (ZeroEstimates.Field.Quantitative2.ZeroProfileEstimates.norm_finsetBoxSum_le E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, norm2 ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [AuxiliaryTheory.MetricCone.normOf_smul]
    exact mul_le_mul_of_nonneg_left (ZeroEstimates.Field.Quantitative2.PartitionNormBounds2.norm_partition_element_comp_le_sqrt E.w hX
      (fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (lift2 (E.w.galoisConjugateBasis 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_to_nnreal_sub_succ_le hσ hr) (Real.sqrt_nonneg _)

theorem dist_low_digits_sum_of_lift_prob (E : ZeroDensityData2 L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : SampleDomain → ResidueVector E.w.D q}
    {X' : SampleDomain → ResidueVector E.w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : prob (fun o => E.w.galoisIntegerLift 1 X o ≠ E.w.galoisIntegerLift 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.piSuffixProd σ r X) (E.piSuffixProd σ r X') ≤ σ 0 * (2 * entropyScale x F) := by
  unfold ZeroDensityData2.piSuffixProd
  refine (dist_finset_box_sum_le3 _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * entropyScale x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (ResidueVector E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.card_copy_sum]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine partition_dist_le_of_disagreement E.w.W
      (hX.1.comp (fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (lift2 (E.w.galoisConjugateBasis 1) x)))
      (hX'.1.comp (fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (lift2 (E.w.galoisConjugateBasis 1) x))) ?_ hx2 hc
    refine le_trans (ZeroEstimates.probability_mono (B := fun o => E.w.galoisIntegerLift 1 X o ≠ E.w.galoisIntegerLift 1 X' o) fun o h he => h ?_) hx
    show coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (E.w.galoisIntegerLift 1 X o) = coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (E.w.galoisIntegerLift 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * entropyScale x F := by unfold entropyScale; positivity
  exact mul_le_mul_of_nonneg_right (sum_to_nnreal_sub_succ_le hσ hr) h0

theorem busemann_low_digits_sum_stability : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : GaloisWeightFamily L) (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q)
      (X' : SampleDomain → ResidueVector E.w.D q'), E.SizeParams m a q → E.SizeParams m a q' → Uniform2 X → Uniform2 X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      prob (fun o => E.w.galoisIntegerLift 1 X o ≠ E.w.galoisIntegerLift 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.evalOrZero a q X) (E.S.nu2 (E.piSuffixProd σ r X)) - E.S.b (E.ℛ.evalOrZero a q' X') (E.S.nu2 (E.piSuffixProd σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.GatheredSumEstimates.boundedStrip_gatherAt (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' hMemAll hMemAllRight hX hX' hRankLe hσ hSigmaAux hCompat hpr
  have hc : k + 40 ≤ E.depth6 := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.hundred_le_T
  have hTPos : 0 < E.sc.T := by linarith
  have hOneLeT : 1 ≤ E.sc.T := by linarith
  have hOneLeZ : 1 ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ hOneLeZ (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have hZLeT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, hESpec⟩, hW⟩, _⟩ := E.width_params_exist
  obtain ⟨_, _, hTPowLeBeta, hBetaLeLo, _⟩ := hW
  have hOneLeBeta : 1 ≤ E.g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hBetaPos : 0 < E.g.β := by linarith
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hBetaTLePow : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.depth6 := le_self_pow₀ hOneLeBetaT (by omega)
  have hTPowLeBetaTPow : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.depth6 :=
    (pow_le_pow_right₀ hOneLeT (by omega : 40 ≤ E.depth6)).trans (pow_le_pow_left₀ hTPos.le (by nlinarith) _)
  have hBetaPowLeUpsilon : (E.g.β * E.sc.T) ^ E.depth6 ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.depth6 := one_le_pow₀ hOneLeBetaT
    have h2 := E.hLoLower
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [ZeroDensityData2.Υ, ZeroDensityData2.P]
    have h4 : (E.g.β * E.sc.T) ^ E.depth6 * (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul hBetaLeLo hBetaLeLo (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have hTwoBetaLe : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have hInvUpsilonLeTau : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) hTwoBetaLe
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have hInvUpsilonLeT : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (hTPowLeBetaTPow.trans hBetaPowLeUpsilon)
  have hInvUpsilonNonneg : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have hInvUpsilonLeHalf : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have hTwoLeTPow : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ hOneLeT (by norm_num : 40 ≠ 0)
      linarith
    refine hInvUpsilonLeT.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hTwoLeTPow
  have hSigmaZeroNonneg : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [hCompat r le_rfl] at this
    exact this
  have hSigmaZero2 : σ 0 ≤ E.g.β * E.Z := hSigmaAux 0
  have haSpec : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hMemAll.1, hMemAll.2.1, E.g, E.width_params_exist, E.hAdmit, hMemAll.2.2.2.1⟩
  have hy : dist (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.dist_gather_le_of_lifts_close (by omega) haSpec hMemAll.2.2.2.2 hMemAllRight.2.2.2.2 hX hX' (hpr.trans hInvUpsilonLeTau)
  have hy2 : dist (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a q' X') ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', hZPrimeMem, hZPrimeSpec⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' hMemAllRight hX'
  have hNormZPrimeLeSqrtT : norm2 z' ≤ Real.sqrt E.sc.T :=
    GenericFiberSampling.norm_le_of_bounded2 E.w.W.mass (Real.sqrt_nonneg _) hZPrimeMem
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq hTPos.le
  have hInvTCubeLeT : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ hOneLeT
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := hOneLeT
  have hNormGatherLe : norm2 (E.ℛ.evalOrZero a q' X') ≤ 2 * E.sc.T := by
    have h1 : norm2 (E.ℛ.evalOrZero a q' X') ≤ dist (E.ℛ.evalOrZero a q' X') z' + norm2 z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have hVolumeZero : E.S.stageFactor.volume3 (E.S.nu2 (E.piSuffixProd σ r X)) = 0 := ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor _
  have hVolumeZeroRight : E.S.stageFactor.volume3 (E.S.nu2 (E.piSuffixProd σ r X')) = 0 := ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor _
  have hL := E.S.stageFactor.abs_pairing_sub_le_dist (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a q' X') hVolumeZero
  have hR := E.S.stageFactor.abs_pairing_sub_le_norm (E.ℛ.evalOrZero a q' X') hVolumeZero hVolumeZeroRight
  have hDistLe : dist (E.S.nu2 (E.piSuffixProd σ r X)) ImportedChain.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.stageFactor.dist_center_origin _)) ?_
    refine (Filtration2.norm_truncation_le E.S.stageFactor.mass_eq_one _).trans ((norm_piSuffixProd_le E hX hσ hCompat hMemAll.2.2.2.2).trans ?_)
    exact mul_le_mul hSigmaZero2 hsq (Real.sqrt_nonneg _) (by positivity)
  have hCardLogLeZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZPos
      _ ≤ E.Z := by linarith
  have hCardLogNonneg : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul hRankLe hCardLogLeZ hCardLogNonneg hZPos.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul hZLeT hZLeT hZPos.le hTPos.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hf := ZeroEstimates.Field.Quantitative2.WeightEstimates2.conditional_entropy_error_le_inv_pow hT hInvUpsilonNonneg hInvUpsilonLeT
  have hdn : dist (E.S.nu2 (E.piSuffixProd σ r X)) (E.S.nu2 (E.piSuffixProd σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.center_dist_le E.S.stageFactor _ _).trans
      ((dist_low_digits_sum_of_lift_prob E hX hX' hσ hCompat hpr hInvUpsilonLeHalf hF).trans ?_)
    have h0 : 0 ≤ 2 * entropyScale (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold entropyScale; positivity
    calc σ 0 * (2 * entropyScale (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul hSigmaZero2 (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have hZPowPos : 0 < E.Z ^ (k + 1) := by positivity
  have hZMulPowLeT : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have hFourTCubeLe : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.depth6 := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT (by omega)
    have h6 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left hZMulPowLeT (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := h6
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.depth6 := h5
  have hThirtyTwoLe : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have hTLeTPow : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ hOneLeT (by norm_num)
    have h6 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left hZMulPowLeT (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := h6
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have hCrossTermLe : 2 * dist (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a q' X') * dist (E.S.nu2 (E.piSuffixProd σ r X)) ImportedChain.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a q' X') * dist (E.S.nu2 (E.piSuffixProd σ r X)) ImportedChain.o
        ≤ 2 * ((E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.depth6)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hFourTCubeLe) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have hNormDistLe : 2 * norm2 (E.ℛ.evalOrZero a q' X') * dist (E.S.nu2 (E.piSuffixProd σ r X)) (E.S.nu2 (E.piSuffixProd σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * norm2 (E.ℛ.evalOrZero a q' X') * dist (E.S.nu2 (E.piSuffixProd σ r X)) (E.S.nu2 (E.piSuffixProd σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hThirtyTwoLe) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.evalOrZero a q X) (E.S.nu2 (E.piSuffixProd σ r X)) - E.S.b (E.ℛ.evalOrZero a q' X') (E.S.nu2 (E.piSuffixProd σ r X'))|
      ≤ |E.S.b (E.ℛ.evalOrZero a q X) (E.S.nu2 (E.piSuffixProd σ r X)) - E.S.b (E.ℛ.evalOrZero a q' X') (E.S.nu2 (E.piSuffixProd σ r X))| +
        |E.S.b (E.ℛ.evalOrZero a q' X') (E.S.nu2 (E.piSuffixProd σ r X)) - E.S.b (E.ℛ.evalOrZero a q' X') (E.S.nu2 (E.piSuffixProd σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.evalOrZero a q X) (E.ℛ.evalOrZero a q' X') * dist (E.S.nu2 (E.piSuffixProd σ r X)) ImportedChain.o +
        2 * norm2 (E.ℛ.evalOrZero a q' X') * dist (E.S.nu2 (E.piSuffixProd σ r X)) (E.S.nu2 (E.piSuffixProd σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add hCrossTermLe hNormDistLe
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end ZetaTheory.ZeroDensityData2.BusemannLiftStability

end
