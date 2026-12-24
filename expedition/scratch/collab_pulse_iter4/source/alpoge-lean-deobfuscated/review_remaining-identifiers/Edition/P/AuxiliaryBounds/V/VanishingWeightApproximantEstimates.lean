/- Reading edition
Bounds distances and Gram pairings of combined approximants and weighted sums built from
vanishing weight data, controlling errors through disagreement probabilities and an
entropy term.
-/

module
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar
public import P.AuxiliaryBounds.T.TransferredGramLowerBound
public import P.AuxiliaryBounds.G.GaloisVanishingWeightGramBounds
public import P.AuxiliaryBounds.F.FieldVanishingWeightShiftStability
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.M.MixedRowSumsAndSquaredDistance
public import P.AuxiliaryBounds.F.FirstMomentOfBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L}
  {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem dist_foldr_box_le_sum_dist {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (l : List ι) (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_box_sum_le_sum_dist2 {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_le_sum_dist _ _ _

private theorem sum_gram_le_gram_foldr_box {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (l : List ι) (z : W.M.F)
    (u : ι → W.M.F) : (l.map fun i => pairing2 z (u i)).sum ≤ pairing2 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (inner_box_left_of_compatible _ _ _)

private theorem sum_gram_le_gram_finset_box_sum3 {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (z : W.M.F) : ∑ i ∈ s, pairing2 (u i) z ≤ pairing2 (coneSum s u) z := by
  rw [inner_comm]
  simp_rw [inner_comm (u _) z]
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact sum_gram_le_gram_foldr_box _ _ _

private theorem galois_lift_disagree_le {m : ℕ} (X X' : SampleDomain → ResidueVector w.D m) :
    prob (fun o => w.galoisIntegerLift β X o ≠ w.galoisIntegerLift β X' o) ≤ prob (fun o => X o ≠ X' o) :=
  AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o h heq => h (by simp only [Setup2.galoisIntegerLift]; rw [heq])

private theorem fixed_by_stabilizer_zero4 {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : W.M.F) :=
  fun g _ => action_zero g

theorem Setup2.combined_approximant_dist_le {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (hc : w.supportedSet ≤ sc.T)
    (X X' : ∀ α, SampleDomain → ResidueVector w.D (q α)) {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, SampleDomain → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : Uniform2 fun o α => (X α o, W α o))
    (hX' : ∀ α, Uniform2 (X' α)) (κ : ∀ α, Δ α → 𝓞 L) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, (Fintype.card w.D : ℝ) * maxCoordAbs (w.galoisConjugateBasis β) (κ α d) ≤ τ₀ * q α)
    (hpr : ∀ α, prob (fun o => X' α o ≠ w.shiftByIntegralVector β (X α) (fun o => κ α (W α o)) o) ≤ τ₀) :
    dist (w.combinedApproximant J X' ⊞₂ partitionValue w.W (fun o α => W α o)) (w.combinedApproximant J X ⊞₂ partitionValue w.W (fun o α => W α o)) ≤
      Fintype.card σ * (70 * sc.e + 40 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, hIndep⟩ := nondegenerate_family_iff.1 hU
  have hXNondeg7 : ∀ α, Uniform2 (X α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).1
  have hWNondeg : ∀ α, Uniform2 (W α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).2.1
  have hIndepXW : ∀ α, Indep (X α) (W α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).2.2
  have hTransvNondeg : ∀ α, Uniform2 (w.shiftByIntegralVector β (X α) (fun o => κ α (W α o))) := fun α =>
    (Indep.shearMatrix (hXNondeg7 α) (hIndepXW α) fun d => Equiv.addRight (coordReduce (w.galoisConjugateBasis β) (q α) (κ α d))).1
  have hΦ : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by unfold entropyScale; positivity
  have hWProp : mutuallyIndep W := mutuallyIndep_comp hIndep fun α => Prod.snd
  have hPartSum : partitionValue w.W (fun o α => W α o) = coneSum Finset.univ fun α => partitionValue w.W (W α) := by
    have h := partition_subfamily_eq_mixRows w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ hWProp (fun α => (hWNondeg α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold mixRows
    refine finsetBoxSum_congr fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, InFixedPolar (partitionValue w.W (W α)) ∧ Invariant2 (fun o => (X α o, W α o)) (partitionValue w.W (W α)) := fun α =>
    ⟨polar_partitionElement (hWNondeg α).1, (partitionElement_fixedByStabilizer (hWNondeg α).1).mono fun o o' h => congrArg Prod.snd h⟩
  have hIndexJ : ∀ α, InFixedPolar ((J α).Y (X α)) ∧ Invariant2 (fun o => (X α o, W α o)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toRationalApproximantFamily.outputNode _ (hXNondeg7 α), ((J α).toRationalApproximantFamily.fix _ (hXNondeg7 α)).mono fun o o' h => congrArg Prod.fst h⟩
  have hPolarStep : ∀ α, InFixedPolar ((J α).Y (w.shiftByIntegralVector β (X α) (fun o => κ α (W α o)))) ∧
      Invariant2 (fun o => (X α o, W α o)) ((J α).Y (w.shiftByIntegralVector β (X α) (fun o => κ α (W α o)))) := fun α =>
    ⟨(J α).toRationalApproximantFamily.outputNode _ (hTransvNondeg α), ((J α).toRationalApproximantFamily.fix _ (hTransvNondeg α)).mono fun o o' h => by
      have h1 : X α o = X α o' := congrArg Prod.fst h
      have h2 : W α o = W α o' := congrArg Prod.snd h
      simp only [Setup2.shiftByIntegralVector, h1, h2]⟩
  have hSplitCoords := splitPowerCoordinates (h := w.toLocalExpansionData) hIndep hIndexJ hF
  have r1 := splitPowerCoordinates (h := w.toLocalExpansionData) hIndep hPolarStep hF
  calc dist (w.combinedApproximant J X' ⊞₂ partitionValue w.W (fun o α => W α o)) (w.combinedApproximant J X ⊞₂ partitionValue w.W (fun o α => W α o))
      ≤ dist (w.combinedApproximant J X' ⊞₂ partitionValue w.W (fun o α => W α o))
          (w.combinedApproximant J (fun α => w.shiftByIntegralVector β (X α) (fun o => κ α (W α o))) ⊞₂ partitionValue w.W (fun o α => W α o)) +
        dist (w.combinedApproximant J (fun α => w.shiftByIntegralVector β (X α) (fun o => κ α (W α o))) ⊞₂ partitionValue w.W (fun o α => W α o))
          (w.combinedApproximant J X ⊞₂ partitionValue w.W (fun o α => W α o)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold Setup2.combinedApproximant
        refine (dist_finset_box_sum_le_sum_dist2 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact Setup2.VanishingWeights.dist_le_of_disagreement w (J α) hc (J α) (hX' α) (hTransvNondeg α) hTauBound7
          ((galois_lift_disagree_le w _ _).trans (hpr α))
      · rw [hPartSum]
        unfold Setup2.combinedApproximant
        rw [hSplitCoords.1, r1.1]
        refine (dist_finset_box_sum_le_sum_dist2 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((entropy_le_log_card (hWNondeg α).1).trans (hΔ α)).trans sc.threshold_le_half
        exact Setup2.VanishingWeights.dist_transvection_le_add_entropy_error w (J α) hc (hXNondeg7 α) (hWNondeg α).1 (hIndepXW α) hH (κ α) hTauBound7 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem Setup2.weighted_sum_dist_le {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (hc : w.supportedSet ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : ∀ α, Uniform2 (X α))
    (hX' : ∀ α, Uniform2 (X' α)) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4) (hpr : ∀ α, prob (fun o => X α o ≠ X' α o) ≤ τ₀) :
    dist (w.weightedVanishingSum J s X) (w.weightedVanishingSum J s X') ≤
      Fintype.card σ * s₀ * (20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold Setup2.weightedVanishingSum
  refine (dist_finset_box_sum_le_sum_dist2 _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.tPowInvPos
    unfold entropyScale
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [MetricCone.dist_smul_smul]
        have h1 := Setup2.VanishingWeights.dist_le_of_disagreement w (J α) hc (J α) (hX α) (hX' α) hTauBound7
          ((galois_lift_disagree_le w _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem Setup2.weighted_sum_gram_lower_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (hc : w.supportedSet ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : ∀ α, Uniform2 (X α))
    (B : SignedDigitExpansion) (hB : norm2 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * totalWeight5 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      pairing2 (w.weightedVanishingSum J s X) (B.neg2 w.W) := by
  unfold Setup2.weightedVanishingSum
  refine le_trans ?_ (sum_gram_le_gram_finset_box_sum3 _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.tPowInvPos
    positivity
  calc -(∑ α, (s α : ℝ) * totalWeight5 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-totalWeight5 sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, pairing2 (s α • (J α).Y (X α)) (B.neg2 w.W) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [inner_smul_left2]
        have h1 := Setup2.VanishingWeights.gram_signedDigit_lower_bound w (J α) hc (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem Setup2.combined_approximant_gram_lower {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α)) (hc : w.supportedSet ≤ sc.T)
    (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : ∀ α, Uniform2 (X α)) {Δ : Type} (Z : SampleDomain → Δ) (hDataZ : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ pairing2 (w.combinedApproximant J X) (partitionValue w.W Z) := by
  unfold Setup2.combinedApproximant
  refine le_trans ?_ (sum_gram_le_gram_finset_box_sum3 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => Setup2.VanishingWeights.gram_partition_lower_bound w (J α) hc (hX α) hDataZ hH

theorem Setup2.combined_approximant_gram_lower_bound {b a c : σ → ℕ → ℝ → ℝ≥0} {hU2 primeModuli : σ → ℕ} [∀ α, NeZero (hU2 α)] [∀ α, NeZero (primeModuli α)]
    (J : ∀ α, w.VanishingWeights sc β (q α) (b α)) (hc : w.supportedSet ≤ sc.T) (frameData5 : ∀ α, w.VanishingWeights sc β (hU2 α) (a α))
    (excluded : ∀ α, w.VanishingWeights sc β (primeModuli α) (c α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    (X Z : ∀ α, SampleDomain → ResidueVector w.D (q α)) (U₀ : ∀ α, SampleDomain → ResidueVector w.D (hU2 α)) (values4 : ∀ α, SampleDomain → ResidueVector w.D (primeModuli α))
    (hU : Uniform2 fun o α => (Z α o, U₀ α o, values4 α o))
    (hXDetermined2 : ∀ α, determinedBy (X α) (fun o => (Z α o, U₀ α o, values4 α o))) (hXY : ∀ α, Uniform2 (pair2 (X α) (values4 α)))
    {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hpr : ∀ α, prob (fun o => w.galoisIntegerLift β (X α) o ≠ w.galoisIntegerLift β (Z α) o + w.galoisIntegerLift β (U₀ α) o) ≤ τ₀) :
    ∑ α, (s α : ℝ) * crossEnergy sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      pairing2 (w.combinedApproximant J X) ((w.weightedVanishingSum frameData5 s U₀ ⊞₂ w.weightedVanishingSum excluded s values4) ⊞₂ mixRows w.W Z s) := by
  haveI : w.W.IsDense := w.toLocalExpansionData.toExt.isDense
  obtain ⟨hPairsNondeg, hRestriction⟩ := nondegenerate_family_iff.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.tPowInvPos
    unfold entropyScale
    positivity
  have hPolarAdd : ∀ x y : w.W.M.F, InFixedPolar x → InFixedPolar y → InFixedPolar (x ⊞₂ y) := (ZeroEstimates.Field.Ext.polar_weighted_box w.toLocalExpansionData.toExt).2.1
  have hXNondeg7 : ∀ α, Uniform2 (X α) := fun α => (nondegenerate_pair_iff.1 (hXY α)).1
  have hZNondeg : ∀ α, Uniform2 (Z α) := fun α => (nondegenerate_pair_iff.1 (hPairsNondeg α)).1
  have hUZeroNondeg : ∀ α, Uniform2 (U₀ α) := fun α => (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 (hPairsNondeg α)).2.1).1
  have hAuxNondeg : ∀ α, Uniform2 (values4 α) := fun α => (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 (hPairsNondeg α)).2.1).2.1
  have hA : ∀ α, InFixedPolar (s α • (frameData5 α).Y (U₀ α)) ∧
      Invariant2 (fun o => (Z α o, U₀ α o, values4 α o)) (s α • (frameData5 α).Y (U₀ α)) := fun α =>
    ⟨((frameData5 α).toRationalApproximantFamily.outputNode _ (hUZeroNondeg α)).smul _,
      (TowerApproximation.fixed_smul ((frameData5 α).toRationalApproximantFamily.fix _ (hUZeroNondeg α)) _).mono fun o o' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, InFixedPolar (s α • (excluded α).Y (values4 α)) ∧
      Invariant2 (fun o => (Z α o, U₀ α o, values4 α o)) (s α • (excluded α).Y (values4 α)) := fun α =>
    ⟨((excluded α).toRationalApproximantFamily.outputNode _ (hAuxNondeg α)).smul _,
      (TowerApproximation.fixed_smul ((excluded α).toRationalApproximantFamily.fix _ (hAuxNondeg α)) _).mono fun o o' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, InFixedPolar (s α • partitionValue w.W (Z α)) ∧
      Invariant2 (fun o => (Z α o, U₀ α o, values4 α o)) (s α • partitionValue w.W (Z α)) := fun α =>
    ⟨(polar_partitionElement (hZNondeg α).1).smul _,
      (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer (hZNondeg α).1) _).mono fun o o' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, InFixedPolar (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ∧
      Invariant2 (fun o => (Z α o, U₀ α o, values4 α o)) (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) := fun α =>
    ⟨hPolarAdd _ _ (hA α).1 (hC α).1, TowerApproximation.fixed_box (hA α).2 (hC α).2⟩
  have hPolarSum : ∀ α, InFixedPolar ((s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.W (Z α)) ∧
      Invariant2 (fun o => (Z α o, U₀ α o, values4 α o))
        ((s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.W (Z α)) := fun α =>
    ⟨hPolarAdd _ _ (hAC α).1 (hF α).1, TowerApproximation.fixed_box (hAC α).2 (hF α).2⟩
  have hIndexJ : ∀ α, InFixedPolar ((J α).Y (X α)) ∧ Invariant2 (fun o => (Z α o, U₀ α o, values4 α o)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toRationalApproximantFamily.outputNode _ (hXNondeg7 α), ((J α).toRationalApproximantFamily.fix _ (hXNondeg7 α)).mono (hXDetermined2 α)⟩
  have r1 := splitPowerCoordinates (h := w.toLocalExpansionData) hRestriction hA hC
  have r2 := splitPowerCoordinates (h := w.toLocalExpansionData) hRestriction hAC hF
  have hSplit := splitPowerCoordinates (h := w.toLocalExpansionData) hRestriction hIndexJ hPolarSum
  have key : ∀ α, (s α : ℝ) * crossEnergy sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      pairing2 ((J α).Y (X α)) ((s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.W (Z α)) := by
    intro α
    obtain ⟨hZNondeg2, hUY, hIndepZU⟩ := nondegenerate_pair_iff.1 (hPairsNondeg α)
    have hZUPairNondeg : Uniform2 (pair2 (Z α) (U₀ α)) :=
      nondegenerate_pair_iff.2 ⟨hZNondeg2, hUZeroNondeg α, hIndepZU.mono (fun _ _ h => h) fun o o' h => congrArg Prod.fst h⟩
    have hg := scaled_pairing_sub_error_le_gram w (J α) hc (frameData5 α) (s α) hZUPairNondeg (hXNondeg7 α) hTauBound7 (hpr α)
    have hZPolar : InFixedPolar (s α • partitionValue w.W (Z α)) := (polar_partitionElement (hZNondeg α).1).smul _
    have hUFixed : Invariant2 (pair2 (U₀ α) (values4 α)) (s α • (frameData5 α).Y (U₀ α)) :=
      (TowerApproximation.fixed_smul ((frameData5 α).toRationalApproximantFamily.fix _ (hUZeroNondeg α)) _).mono fun o o' h => congrArg Prod.fst h
    have hCf : Invariant2 (pair2 (U₀ α) (values4 α)) (s α • (excluded α).Y (values4 α)) :=
      (TowerApproximation.fixed_smul ((excluded α).toRationalApproximantFamily.fix _ (hAuxNondeg α)) _).mono fun o o' h => congrArg Prod.snd h
    have hSumEq : (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.W (Z α) =
        s α • (excluded α).Y (values4 α) ⊞₂ (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • partitionValue w.W (Z α)) := by
      rw [box_comm _ (s α • partitionValue w.W (Z α)), box_comm (s α • (frameData5 α).Y (U₀ α)),
        TowerApproximation.box_interchange_of_indep hIndepZU hZPolar (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer (hZNondeg α).1) _) hCf hUFixed,
        box_comm (s α • partitionValue w.W (Z α))]
    have hAuxPolar : InFixedPolar (s α • (excluded α).Y (values4 α)) := ((excluded α).toRationalApproximantFamily.outputNode _ (hAuxNondeg α)).smul _
    have hGramZero : pairing2 (s α • (excluded α).Y (values4 α)) ((J α).Y (X α)) = 0 := by
      have hi := DigitPartitions.gram_box_indep (W := w.W) (nondegenerate_pair_iff.1 (hXY α)).2.2.symm (y := 0) hAuxPolar
        (TowerApproximation.fixed_smul ((excluded α).toRationalApproximantFamily.fix _ (hAuxNondeg α)) _) (fixed_by_stabilizer_zero4 _) ((J α).toRationalApproximantFamily.fix _ (hXNondeg7 α))
      rwa [box_zero, gram_zero_left4] at hi
    rw [hSumEq]
    have h1 := inner_box_left_of_compatible ((J α).Y (X α)) (s α • (excluded α).Y (values4 α))
      (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • partitionValue w.W (Z α))
    rw [inner_comm _ (s α • (excluded α).Y (values4 α)), hGramZero, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * crossEnergy sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * crossEnergy sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold Setup2.combinedApproximant Setup2.weightedVanishingSum mixRows
  rw [r1.1, r2.1, hSplit.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end ZeroEstimates.Field.Quantitative2
