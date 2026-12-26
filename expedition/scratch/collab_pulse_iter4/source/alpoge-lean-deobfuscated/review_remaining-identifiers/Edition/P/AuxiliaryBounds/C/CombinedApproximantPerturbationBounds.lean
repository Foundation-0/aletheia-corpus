/- Reading edition
Bounds how far weighted sums of approximants move when the random inputs are slightly
perturbed, combining distance, Gram and entropy estimates into explicit error terms with
constants such as 70 and 10000.
-/

module

public import P.AuxiliaryBounds.W.WeightedRowMixturesOfConeInput
public import P.AuxiliaryBounds.S.ScaledCrossEnergyGramLowerBound
public import P.AuxiliaryBounds.V.VanishingWeightGramBounds
public import P.AuxiliaryBounds.V.VanishingWeightShiftStability
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.M.MixedRowSumsAndSquaredDistance
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2) {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem dist_foldr_box_add_le_sum {A : ArithmeticModel} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_box_sum_le_sum {A : ArithmeticModel} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_add_le_sum _ _ _

private theorem sum_gram_le_gram_foldr_box_add {A : ArithmeticModel} {ι : Type} (l : List ι) (z : A.M.F) (u : ι → A.M.F) :
    (l.map fun i => pairing2 z (u i)).sum ≤ pairing2 z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (inner_box_left_of_compatible _ _ _)

private theorem sum_gram_le_gram_finset_box_sum2 {A : ArithmeticModel} {ι : Type} (s : Finset ι) (u : ι → A.M.F) (z : A.M.F) :
    ∑ i ∈ s, pairing2 (u i) z ≤ pairing2 (coneSum s u) z := by
  rw [inner_comm]
  simp_rw [inner_comm (u _) z]
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact sum_gram_le_gram_foldr_box_add _ _ _

private theorem prob_integerLift_ne_le {m : ℕ} (X X' : SampleDomain → ZMod m) :
    prob (fun ω => lift2 X ω ≠ lift2 X' ω) ≤ prob (fun ω => X ω ≠ X' ω) :=
  AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω h heq => h (by unfold lift2; rw [heq])

private theorem fixed_by_stabilizer_zero2 {A : ArithmeticModel} {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : A.M.F) := fun g _ => action_zero g

theorem Setup2.combined_approximant_dist_le {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (X X' : ∀ α, SampleDomain → ZMod (q α))
    {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, SampleDomain → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : Uniform2 fun ω α => (X α ω, W α ω))
    (hX' : ∀ α, Uniform2 (X' α)) (κ : ∀ α, Δ α → ℤ) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, |(κ α d : ℝ)| ≤ τ₀ * q α)
    (hpr : ∀ α, prob (fun ω => X' α ω ≠ shift2 (X α) (fun ω => κ α (W α ω)) ω) ≤ τ₀) :
    dist (w.combinedApproximant J X' ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω))
        (w.combinedApproximant J X ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω)) ≤
      Fintype.card σ * (70 * sc.e + 40 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, hIndep⟩ := nondegenerate_family_iff.1 hU
  have hXNondeg7 : ∀ α, Uniform2 (X α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).1
  have hWNondeg : ∀ α, Uniform2 (W α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).2.1
  have hIndepXW : ∀ α, Indep (X α) (W α) := fun α => (nondegenerate_pair_iff.1 (hV1 α)).2.2
  have hShiftNondeg : ∀ α, Uniform2 (shift2 (X α) (fun ω => κ α (W α ω))) := fun α =>
    (Indep.shearMatrix (hXNondeg7 α) (hIndepXW α) fun d => Equiv.addRight ((κ α d : ℤ) : ZMod (q α))).1
  have hΦ : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by unfold entropyScale; positivity
  have hWProp : mutuallyIndep W := mutuallyIndep_comp hIndep fun α => Prod.snd
  have hPartElemEqSum : partitionValue w.A.toEquivariantModel (fun ω α => W α ω) = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (W α) := by
    have h := partition_subfamily_eq_mixRows w.A.toEquivariantModel ⟨(2 : ℚ), by norm_num, by norm_num⟩ hWProp (fun α => (hWNondeg α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold mixRows
    refine finsetBoxSum_congr fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (partitionValue w.A.toEquivariantModel (W α)).mean2 = 0 ∧
      Invariant2 (fun ω => (X α ω, W α ω)) (partitionValue w.A.toEquivariantModel (W α)) := fun α =>
    ⟨firstMoment_partitionElement _ (hWNondeg α).1, (partitionElement_fixedByStabilizer (hWNondeg α).1).mono fun ω ω' h => congrArg Prod.snd h⟩
  have hIndexJ : ∀ α, ((J α).Y (X α)).mean2 = 0 ∧ Invariant2 (fun ω => (X α ω, W α ω)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toRationalApproximantFamily.mean _ (hXNondeg7 α), ((J α).toRationalApproximantFamily.fix _ (hXNondeg7 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hShiftMomentZero : ∀ α, ((J α).Y (shift2 (X α) (fun ω => κ α (W α ω)))).mean2 = 0 ∧
      Invariant2 (fun ω => (X α ω, W α ω)) ((J α).Y (shift2 (X α) (fun ω => κ α (W α ω)))) := fun α =>
    ⟨(J α).toRationalApproximantFamily.mean _ (hShiftNondeg α), ((J α).toRationalApproximantFamily.fix _ (hShiftNondeg α)).mono fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [shift2, h1, h2]⟩
  have hSplitCoordF := splitPowerCoordinates hIndep hIndexJ hF
  have r1 := splitPowerCoordinates hIndep hShiftMomentZero hF
  calc dist (w.combinedApproximant J X' ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω))
        (w.combinedApproximant J X ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω))
      ≤ dist (w.combinedApproximant J X' ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω))
          (w.combinedApproximant J (fun α => shift2 (X α) (fun ω => κ α (W α ω))) ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω)) +
        dist (w.combinedApproximant J (fun α => shift2 (X α) (fun ω => κ α (W α ω))) ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω))
          (w.combinedApproximant J X ⊞₂ partitionValue w.A.toEquivariantModel (fun ω α => W α ω)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold Setup2.combinedApproximant
        refine (dist_finset_box_sum_le_sum _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact Setup2.VanishingWeights.dist_le_of_disagreement w (J α) (J α) (hX' α) (hShiftNondeg α) hTauBound7
          ((prob_integerLift_ne_le _ _).trans (hpr α))
      · rw [hPartElemEqSum]
        unfold Setup2.combinedApproximant
        rw [hSplitCoordF.1, r1.1]
        refine (dist_finset_box_sum_le_sum _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((entropy_le_log_card (hWNondeg α).1).trans (hΔ α)).trans sc.threshold_le_half
        exact Setup2.VanishingWeights.dist_shift_box_le_with_entropy w (J α) (hXNondeg7 α) (hWNondeg α).1 (hIndepXW α) hH (κ α) hTauBound7 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem Setup2.weighted_sum_dist_le {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, SampleDomain → ZMod (q α)) (hX : ∀ α, Uniform2 (X α)) (hX' : ∀ α, Uniform2 (X' α))
    {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4) (hpr : ∀ α, prob (fun ω => X α ω ≠ X' α ω) ≤ τ₀) :
    dist (w.weightedVanishingSum J s X) (w.weightedVanishingSum J s X') ≤ Fintype.card σ * s₀ * (20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold Setup2.weightedVanishingSum
  refine (dist_finset_box_sum_le_sum _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.tPowInvPos
    unfold entropyScale
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [MetricCone.dist_smul_smul]
        have h1 := Setup2.VanishingWeights.dist_le_of_disagreement w (J α) (J α) (hX α) (hX' α) hTauBound7
          ((prob_integerLift_ne_le _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem Setup2.gram_weighted_neg_lower_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X : ∀ α, SampleDomain → ZMod (q α)) (hX : ∀ α, Uniform2 (X α)) (B : SignedDigitExpansion)
    (hB : norm2 (B.top w.A.toEquivariantModel) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * totalWeight5 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      pairing2 (w.weightedVanishingSum J s X) (B.neg2 w.A.toEquivariantModel) := by
  unfold Setup2.weightedVanishingSum
  refine le_trans ?_ (sum_gram_le_gram_finset_box_sum2 _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.tPowInvPos
    positivity
  calc -(∑ α, (s α : ℝ) * totalWeight5 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-totalWeight5 sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, pairing2 (s α • (J α).Y (X α)) (B.neg2 w.A.toEquivariantModel) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [inner_smul_left2]
        have h1 := Setup2.VanishingWeights.gram_signedDigit_lower_bound w (J α) (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem Setup2.gram_partition_element_lower_bound {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (X : ∀ α, SampleDomain → ZMod (q α))
    (hX : ∀ α, Uniform2 (X α)) {Δ : Type} (Z : SampleDomain → Δ) (hDataZ : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ pairing2 (w.combinedApproximant J X) (partitionValue w.A.toEquivariantModel Z) := by
  unfold Setup2.combinedApproximant
  refine le_trans ?_ (sum_gram_le_gram_finset_box_sum2 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => Setup2.VanishingWeights.gram_partition_lower_bound w (J α) (hX α) hDataZ hH

theorem Setup2.combined_approximant_gram_lower_bound {b a c : σ → ℕ → ℝ → ℝ≥0} {hU2 modulusC : σ → ℕ} [∀ α, NeZero (hU2 α)] [∀ α, NeZero (modulusC α)]
    (J : ∀ α, w.VanishingWeights sc (q α) (b α)) (frameData5 : ∀ α, w.VanishingWeights sc (hU2 α) (a α)) (excluded : ∀ α, w.VanishingWeights sc (modulusC α) (c α))
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X Z : ∀ α, SampleDomain → ZMod (q α))
    (U₀ : ∀ α, SampleDomain → ZMod (hU2 α)) (values4 : ∀ α, SampleDomain → ZMod (modulusC α))
    (hU : Uniform2 fun ω α => (Z α ω, U₀ α ω, values4 α ω))
    (hXDetermined3 : ∀ α, determinedBy (X α) (fun ω => (Z α ω, U₀ α ω, values4 α ω))) (hXY : ∀ α, Uniform2 (pair2 (X α) (values4 α)))
    {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4) (hpr : ∀ α, prob (fun ω => lift2 (X α) ω ≠ lift2 (Z α) ω + lift2 (U₀ α) ω) ≤ τ₀) :
    ∑ α, (s α : ℝ) * crossEnergy sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      pairing2 (w.combinedApproximant J X) ((w.weightedVanishingSum frameData5 s U₀ ⊞₂ w.weightedVanishingSum excluded s values4) ⊞₂ mixRows w.A.toEquivariantModel Z s) := by
  obtain ⟨hPairsNondeg, hRestriction⟩ := nondegenerate_family_iff.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.tPowInvPos
    unfold entropyScale
    positivity
  have hXNondeg7 : ∀ α, Uniform2 (X α) := fun α => (nondegenerate_pair_iff.1 (hXY α)).1
  have hZNondeg : ∀ α, Uniform2 (Z α) := fun α => (nondegenerate_pair_iff.1 (hPairsNondeg α)).1
  have hUZeroNondeg : ∀ α, Uniform2 (U₀ α) := fun α => (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 (hPairsNondeg α)).2.1).1
  have hAuxNondeg : ∀ α, Uniform2 (values4 α) := fun α => (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 (hPairsNondeg α)).2.1).2.1
  have hA : ∀ α, (s α • (frameData5 α).Y (U₀ α)).mean2 = 0 ∧
      Invariant2 (fun ω => (Z α ω, U₀ α ω, values4 α ω)) (s α • (frameData5 α).Y (U₀ α)) := fun α =>
    ⟨by rw [Filtration2.degree_smul, (frameData5 α).toRationalApproximantFamily.mean _ (hUZeroNondeg α), mul_zero],
      (TowerApproximation.fixed_smul ((frameData5 α).toRationalApproximantFamily.fix _ (hUZeroNondeg α)) _).mono fun ω ω' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, (s α • (excluded α).Y (values4 α)).mean2 = 0 ∧
      Invariant2 (fun ω => (Z α ω, U₀ α ω, values4 α ω)) (s α • (excluded α).Y (values4 α)) := fun α =>
    ⟨by rw [Filtration2.degree_smul, (excluded α).toRationalApproximantFamily.mean _ (hAuxNondeg α), mul_zero],
      (TowerApproximation.fixed_smul ((excluded α).toRationalApproximantFamily.fix _ (hAuxNondeg α)) _).mono fun ω ω' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, (s α • partitionValue w.A.toEquivariantModel (Z α)).mean2 = 0 ∧
      Invariant2 (fun ω => (Z α ω, U₀ α ω, values4 α ω)) (s α • partitionValue w.A.toEquivariantModel (Z α)) := fun α =>
    ⟨by rw [Filtration2.degree_smul, firstMoment_partitionElement _ (hZNondeg α).1, mul_zero],
      (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer (hZNondeg α).1) _).mono fun ω ω' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)).mean2 = 0 ∧
      Invariant2 (fun ω => (Z α ω, U₀ α ω, values4 α ω)) (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) := fun α =>
    ⟨by rw [Filtration2.degree_box, (hA α).1, (hC α).1, add_zero], TowerApproximation.fixed_box (hA α).2 (hC α).2⟩
  have hCombMomentZero : ∀ α, ((s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.A.toEquivariantModel (Z α)).mean2 = 0 ∧
      Invariant2 (fun ω => (Z α ω, U₀ α ω, values4 α ω))
        ((s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.A.toEquivariantModel (Z α)) := fun α =>
    ⟨by rw [Filtration2.degree_box, (hAC α).1, (hF α).1, add_zero], TowerApproximation.fixed_box (hAC α).2 (hF α).2⟩
  have hIndexJ : ∀ α, ((J α).Y (X α)).mean2 = 0 ∧ Invariant2 (fun ω => (Z α ω, U₀ α ω, values4 α ω)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toRationalApproximantFamily.mean _ (hXNondeg7 α), ((J α).toRationalApproximantFamily.fix _ (hXNondeg7 α)).mono (hXDetermined3 α)⟩
  have r1 := splitPowerCoordinates hRestriction hA hC
  have r2 := splitPowerCoordinates hRestriction hAC hF
  have hSplitCoord := splitPowerCoordinates hRestriction hIndexJ hCombMomentZero
  have key : ∀ α, (s α : ℝ) * crossEnergy sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      pairing2 ((J α).Y (X α)) ((s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.A.toEquivariantModel (Z α)) := by
    intro α
    obtain ⟨hZNondeg2, hUY, hIndepZU⟩ := nondegenerate_pair_iff.1 (hPairsNondeg α)
    have hPairNondeg : Uniform2 (pair2 (Z α) (U₀ α)) :=
      nondegenerate_pair_iff.2 ⟨hZNondeg2, hUZeroNondeg α, hIndepZU.mono (fun _ _ h => h) fun ω ω' h => congrArg Prod.fst h⟩
    have hg := gram_vanishing_weights_partition_lower_bound w (J α) (frameData5 α) (s α) hPairNondeg (hXNondeg7 α) hTauBound7 (hpr α)
    have hZInPolar : InFixedPolar (s α • partitionValue w.A.toEquivariantModel (Z α)) := (polar_partitionElement (hZNondeg α).1).smul _
    have hUFixed : Invariant2 (pair2 (U₀ α) (values4 α)) (s α • (frameData5 α).Y (U₀ α)) :=
      (TowerApproximation.fixed_smul ((frameData5 α).toRationalApproximantFamily.fix _ (hUZeroNondeg α)) _).mono fun ω ω' h => congrArg Prod.fst h
    have hCf : Invariant2 (pair2 (U₀ α) (values4 α)) (s α • (excluded α).Y (values4 α)) :=
      (TowerApproximation.fixed_smul ((excluded α).toRationalApproximantFamily.fix _ (hAuxNondeg α)) _).mono fun ω ω' h => congrArg Prod.snd h
    have hBoxSumEq : (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • (excluded α).Y (values4 α)) ⊞₂ s α • partitionValue w.A.toEquivariantModel (Z α) =
        s α • (excluded α).Y (values4 α) ⊞₂ (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • partitionValue w.A.toEquivariantModel (Z α)) := by
      rw [box_comm _ (s α • partitionValue w.A.toEquivariantModel (Z α)), box_comm (s α • (frameData5 α).Y (U₀ α)),
        TowerApproximation.box_interchange_of_indep hIndepZU hZInPolar (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer (hZNondeg α).1) _) hCf hUFixed,
        box_comm (s α • partitionValue w.A.toEquivariantModel (Z α))]
    have hFrameInPolar : InFixedPolar (s α • (excluded α).Y (values4 α)) := (polar_of_firstMoment_eq_zero ((excluded α).toRationalApproximantFamily.mean _ (hAuxNondeg α))).smul _
    have hGramZero : pairing2 (s α • (excluded α).Y (values4 α)) ((J α).Y (X α)) = 0 := by
      have hi := DigitPartitions.gram_box_indep (W := w.A.toEquivariantModel) (nondegenerate_pair_iff.1 (hXY α)).2.2.symm (y := 0) hFrameInPolar
        (TowerApproximation.fixed_smul ((excluded α).toRationalApproximantFamily.fix _ (hAuxNondeg α)) _) (fixed_by_stabilizer_zero2 _) ((J α).toRationalApproximantFamily.fix _ (hXNondeg7 α))
      rwa [box_zero, gram_zero_left4] at hi
    rw [hBoxSumEq]
    have h1 := inner_box_left_of_compatible ((J α).Y (X α)) (s α • (excluded α).Y (values4 α))
      (s α • (frameData5 α).Y (U₀ α) ⊞₂ s α • partitionValue w.A.toEquivariantModel (Z α))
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
  rw [r1.1, r2.1, hSplitCoord.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end ZeroEstimates
