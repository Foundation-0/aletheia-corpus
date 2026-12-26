/- Reading edition
Derives a lower bound for the Busemann pairing of a combined approximant with a
realization augmented by weighted partition elements, accounting for entropy error.
-/

module
public import P.AuxiliaryBounds.D.DigitRealizationNormBounds
public import P.AuxiliaryBounds.S.StageLinearApproachLowerBound
public import P.AuxiliaryBounds.S.ScaledIntegerLiftCoordinateBounds
public import P.AuxiliaryBounds.S.SignedDigitGramLowerBoundPart2
public import P.AuxiliaryBounds.W.WeightedVanishingSumNormBound
public import P.AuxiliaryBounds.S.ShiftedDigitCoordinateEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem combined_approximant_busemann_lower (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (hW : w.supportedSet ^ 10 ≤ sc.T)
    (π : 𝓞 L) (hIotaEq4 : p.1.ι π = 0) (hPiNe2 : π ≠ 0) (hHousePiLeT : NumberField.house (π : L) ≤ sc.T)
    (hHouseInvLe : NumberField.house ((π : L)⁻¹) ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, SampleDomain → ResidueVector w.D (ST.hU2 α)) (values4 : ∀ α, SampleDomain → ResidueVector w.D (ST.D α * ST.h ^ 2)),
      Uniform2 (fun ω α => (U α ω, values4 α ω)) →
      dist ((w.stageFactor p).nu2 (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) U ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4))
        ((w.stageFactor p).nu2 (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - coordReduce (w.galoisConjugateBasis component2) (ST.hU2 α) (π * lift2 (w.galoisConjugateBasis component2) (values4 α ω))) ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4)) ≤ η)
    {fiber3 : σ → Type} [∀ α, Fintype (fiber3 α)] [∀ α, Nonempty (fiber3 α)]
    (X : SampleDomain → ∀ α, ResidueVector w.D (q α)) (Rx : SampleDomain → ∀ α, fiber3 α) (G : SampleDomain → ST.ResidueSpace) (hU : Uniform2 (pair2 (pair2 X Rx) G)) :
    ∃ (Y₀ : SampleDomain → ∀ α, ResidueVector w.D (ST.D α)) (X'' : SampleDomain → ∀ α, ResidueVector w.D (q α)),
      Uniform2 (pair2 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2) (Y₀ ω α))) ∧
      ∑ α, s α * (crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
            totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scale10.e + entropyErrorBudget ST) +
            400 * ST.scale10.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST)) -
          Fintype.card σ * (70 * ST.scale10.e + 40 * entropyErrorBudget ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.stageFactor p).b (w.combinedApproximant J fun α ω => X ω α)
          ((w.stageFactor p).nu2 (mixRows w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            realizationPoint ST s₀ G)) := by
  classical
  have hI : AdaptedPathDistanceIdentity w.toLocalExpansionData := adapted_path_distance_identity w.toLocalExpansionData
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hWLeT : w.supportedSet ≤ sc.T := by
    rcases le_total w.supportedSet 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num : (10 : ℕ) ≠ 0)).trans hW
  have hWLeST : w.supportedSet ≤ ST.scale10.T := by rw [ST.hFieldsEq.2.2.2.2]; linarith
  have hLogQ : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
  let U : SampleDomain → ∀ α, ResidueVector w.D (ST.hU2 α) := fun ω => (G ω).1
  let V₀ : SampleDomain → ∀ _ : σ, ResidueVector w.D (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : SampleDomain → ∀ _ : σ, ResidueVector w.D ST.h := fun ω => (G ω).2.2.1
  let Lt : SampleDomain → ∀ α, ResidueVector w.D (ST.D α) := fun ω => (G ω).2.2.2
  have hG : pair2 U (pair2 V₀ (pair2 H Lt)) = G := rfl
  have hU' : Uniform2 (pair2 (pair2 X Rx) (pair2 U (pair2 V₀ (pair2 H Lt)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, hVSpec, hVal, hUDetG, hVFiveDet, hWDet, hSevenProp, hvEight, hVPow, hSigmaAux, hAuxSpec, hSigmaU, hAuxBound, hLastSpec⟩ :=
    exists_renaming_shift_repack (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X Rx U V₀ H Lt hU'
  refine ⟨Y₀, correctedZ (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π)
    (shiftedX2 (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀))
      U V₀, ?_, hvEight, ?_⟩
  · rw [← hG]; exact hVPow
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let values4 := packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀
    let Z := shiftedX2 (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h) ST.D (fun _ => π) X U values4
    let W := translationOffset (fun _ => ST.h) ST.D H Lt Y₀
    let liftFamily : ∀ α, SampleDomain → ResidueVector w.D (ST.hU2 α) := fun α ω =>
      U ω α - coordReduce (w.galoisConjugateBasis component2) (ST.hU2 α) (π * lift2 (w.galoisConjugateBasis component2) (values4 ω α))
    let uRealized := w.weightedVanishingSum ST.frameData5 s' (fun α ω => U ω α)
    let e₀ := w.weightedVanishingSum ST.frameData5 s' liftFamily
    let vRealized := w.weightedVanishingSum ST.excluded s' (fun α ω => values4 ω α)
    let wRealized := w.weightedVanishingSum ST.excluded s' (fun α ω => translatedCoordinate (fun _ => ST.h) ST.D values4 W ω α)
    let lRealized := w.weightedVanishingSum ST.excluded s' (fun α ω => combineDigitCoords ST V₀ H Lt ω α)
    let κ : (∀ α, ResidueVector w.D (ST.hU2 α)) × (∀ α, ResidueVector w.D (ST.D α * ST.h ^ 2)) → (∀ α, ResidueVector w.D (q α)) :=
      fun uy α => coordReduce (w.galoisConjugateBasis component2) (q α) (lift2 (w.galoisConjugateBasis component2) (uy.1 α)) -
        coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2) (uy.2 α))
    let κ' : ST.ResidueSpace → (∀ α, ResidueVector w.D (q α)) :=
      fun gg α => coordReduce (w.galoisConjugateBasis component2) (q α) (lift2 (w.galoisConjugateBasis component2) (gg.1 α)) -
        coordReduce (w.galoisConjugateBasis component2) (q α) (π * (ST.D α • lift2 (w.galoisConjugateBasis component2) (gg.2.1 α)))
    let m : (SampleDomain → ∀ α, ResidueVector w.D (q α)) → w.W.M.F := fun E => mixRows w.W (fun α ω => E ω α) s'
    let evalMap : (SampleDomain → ∀ α, ResidueVector w.D (q α)) → w.W.M.F := fun E => w.combinedApproximant J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, values4 ω)) = X := by
      funext ω α
      have := hSevenProp ω α
      simp only [Pi.add_apply, κ]
      rw [this]; abel
    have hEvalEq : ∀ X' : ∀ α, SampleDomain → ResidueVector w.D (q α), w.combinedApproximant J X' = w.weightedVanishingSum J (fun _ => 1) X' := fun X' => by
      simp only [Setup2.combinedApproximant, Setup2.weightedVanishingSum, one_smul]
    have hEqv : Eqv evalMap := by
      intro g E hE
      simp only [evalMap, hEvalEq]
      exact w.weightedVanishingSum_eqv J _ g E hE
    have hFixedPolar : ∀ E, Uniform2 E → InFixedPolar (evalMap E) := fun E hE => by
      simp only [evalMap, hEvalEq]
      exact w.weightedVanishingSum_moment_zero J _ hE
    have hGNondeg : Uniform2 G := Locality.nondegenerate_snd_of_pair hU
    have hX : Uniform2 X := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair hU)
    have hUNondeg2 : Uniform2 U := by
      have h' : Uniform2 (pair2 U (pair2 V₀ (pair2 H Lt))) := by rw [hG]; exact hGNondeg
      exact Locality.nondegenerate_fst_of_pair h'
    have hVNondeg : Uniform2 values4 := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_snd_of_pair hVal))
    have hWNondeg : Uniform2 (translatedCoordinate (fun _ => ST.h) ST.D values4 W) := by
      rw [← hLastSpec]; exact hVNondeg.rename2 hSigmaAux
    obtain ⟨hn1, hn2, hn3, hnFourth, hnLast⟩ := dimension_card_and_lift_bounds ST hLogQ hHousePiLeT hW
    obtain ⟨hIndepRx, hDetV, hDetH, hDetL, hDetY⟩ := shifted_lift_house_bounds ST hLogQ hHousePiLeT hW X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨hLNondeg2, hLSpec⟩ := combined_digit_coords_nondegenerate ST X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨hSigma, hSigmaSpec⟩ := shifted_correction_mismatch_le ST (π := π) X Rx U V₀ H Lt Y₀ hv1 hSigmaAux hAuxSpec hSigmaU hAuxBound hLastSpec
    have hWZeroNondeg : Uniform2 (fun ω α => liftFamily α ω) := hDetV
    have hLNondeg : Uniform2 (combineDigitCoords ST V₀ H Lt) := hLNondeg2
    have hTripleNondeg : Uniform2 (pair2 Z (pair2 G Y₀)) := by rw [← hG]; exact hVSpec
    have hZU : Uniform2 (pair2 Z (pair2 U (pair2 values4 W))) := hVal
    have hUDet : determinedBy U G := by rw [← hG]; exact hUDetG
    have hVDet : determinedBy values4 (pair2 G Y₀) := by rw [← hG]; exact hVFiveDet
    have hWDetG : determinedBy W (pair2 G Y₀) := by rw [← hG]; exact hWDet
    have heU : Invariant2 U uRealized := w.weightedVanishingSum_fixed ST.frameData5 s' hUNondeg2
    have he₀ : Invariant2 (pair2 U values4) e₀ := by
      refine (w.weightedVanishingSum_fixed ST.frameData5 s' hWZeroNondeg).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : values4 ω = values4 ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [liftFamily, h1, h2]
    have hVFixed : Invariant2 values4 vRealized := w.weightedVanishingSum_fixed ST.excluded s' hVNondeg
    have hPairFixed : Invariant2 (pair2 values4 W) wRealized := by
      refine (w.weightedVanishingSum_fixed ST.excluded s' hWNondeg).mono ?_
      intro ω ω' h
      have h1 : values4 ω = values4 ω' := congrArg Prod.fst h
      have h2 : W ω = W ω' := congrArg Prod.snd h
      funext α j
      change values4 ω α j + (((W ω α j).val : ℕ) : ZMod _) = values4 ω' α j + (((W ω' α j).val : ℕ) : ZMod _)
      rw [h1, h2]
    have hGFixed : Invariant2 G lRealized := by
      refine (w.weightedVanishingSum_fixed ST.excluded s' hLNondeg).mono ?_
      intro ω ω' h
      funext α
      show combineDigitCoords ST V₀ H Lt ω α = combineDigitCoords ST V₀ H Lt ω' α
      have e : ∀ o, combineDigitCoords ST V₀ H Lt o =
          combineDigitCoords ST (fun _ => (G o).2.1) (fun _ => (G o).2.2.1) (fun _ => (G o).2.2.2) ω := fun o => rfl
      rw [e ω, e ω', h]
    have hPolar : InFixedPolar uRealized := w.weightedVanishingSum_moment_zero ST.frameData5 s' hUNondeg2
    have hEZeroPolar : InFixedPolar e₀ := w.weightedVanishingSum_moment_zero ST.frameData5 s' hWZeroNondeg
    have hVPolar : InFixedPolar vRealized := w.weightedVanishingSum_moment_zero ST.excluded s' hVNondeg
    have hJointInFixedPolar : InFixedPolar wRealized := w.weightedVanishingSum_moment_zero ST.excluded s' hWNondeg
    have hSecondInFixedPolar : InFixedPolar lRealized := w.weightedVanishingSum_moment_zero ST.excluded s' hLNondeg
    have hSigmaSmulLifted : hSigmaAux • vRealized = wRealized := by
      have := w.weightedVanishingSum_eqv ST.excluded s' hSigmaAux values4 hVNondeg
      exact this.trans (by rw [hLastSpec])
    have hLiftedDistLeEta : dist ((w.stageFactor p).nu2 (uRealized ⊞₂ vRealized)) ((w.stageFactor p).nu2 (e₀ ⊞₂ vRealized)) ≤ η := by
      have hPairUYWNondeg : Uniform2 (pair2 U (pair2 values4 W)) := Locality.nondegenerate_snd_of_pair hVal
      obtain ⟨hUNondeg, hYW, hUYWIndep⟩ := nondegenerate_pair_iff.1 hPairUYWNondeg
      obtain ⟨hYNondeg, -, -⟩ := nondegenerate_pair_iff.1 hYW
      have hUY : Uniform2 (pair2 U values4) :=
        nondegenerate_pair_iff.2 ⟨hUNondeg, hYNondeg, hUYWIndep.mono (Locality.factors_through_self U) (Locality.fst_factors_through_pair values4 W)⟩
      let e : (∀ α, ResidueVector w.D (ST.hU2 α)) × (∀ α, ResidueVector w.D (ST.D α * ST.h ^ 2)) ≃
          ∀ α, ResidueVector w.D (ST.hU2 α) × ResidueVector w.D (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => values4 ω α) (Locality.nondegenerate_comp_equiv hUY e)
    have hT : ST.scale10.T = 2 * sc.T := ST.hFieldsEq.2.2.2.2
    have hWeightedSumDiff : (∑ α, s α * crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scale10.e + entropyErrorBudget ST))) ≤
        pairing2 (evalMap fun ω => Z ω + κ (U ω, values4 ω)) ((e₀ ⊞₂ vRealized) ⊞₂ m Z) := by
      have hpg := w.combined_approximant_gram_lower_bound ST.firstMap hWLeST ST.frameData5 ST.excluded hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) liftFamily
        (fun α ω => values4 ω α) hIndepRx hDetH hDetL hn1 hDetY
      have e2 : evalMap (fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant ST.firstMap (fun α ω => X ω α) := by
        rw [hXκ]; simp only [evalMap, Setup2.combinedApproximant, ST.spec2]
      rw [e2]
      have hn : ST.scale10.n = sc.n := ST.hFieldsEq.2.1
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.beta_pos.le (by linarith)).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * crossEnergy ST.scale10.n (S α).toBoundedStep
            (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) =
          ∑ α, s α * crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [entropyErrorBudget]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (evalMap (rename2 hSigmaAux fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue w.W W)
        (evalMap (fun ω => Z ω + κ (U ω, values4 ω)) ⊞₂ partitionValue w.W W) ≤
        Fintype.card σ * (70 * ST.scale10.e + 40 * entropyErrorBudget ST) := by
      have hRenamedCoordNondeg : ∀ α, Uniform2 (fun ω => rename2 hSigmaAux X ω α) := (nondegenerate_family_iff.1 (hX.rename2 hSigmaAux)).1
      have hps := w.combined_approximant_dist_le ST.firstMap hWLeST (fun α ω => X ω α) (fun α ω => rename2 hSigmaAux X ω α) (fun α ω => W ω α) hnFourth
        hSigma hRenamedCoordNondeg (fun α d => -(π * lift2 (w.galoisConjugateBasis component2) d)) hn1 hnLast (fun α => (hSigmaSpec α).trans hn2)
      have e1 : evalMap (rename2 hSigmaAux fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant ST.firstMap (fun α ω => rename2 hSigmaAux X ω α) := by
        rw [hXκ]; simp only [evalMap, Setup2.combinedApproximant, ST.spec2]
      have e2 : evalMap (fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant ST.firstMap (fun α ω => X ω α) := by
        rw [hXκ]; simp only [evalMap, Setup2.combinedApproximant, ST.spec2]
      rw [e1, e2]
      exact hps
    have ho' : dist wRealized lRealized ≤ Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST) :=
      w.weighted_sum_dist_le ST.excluded hWLeST hs'₀ (fun α ω => translatedCoordinate (fun _ => ST.h) ST.D values4 W ω α)
        (fun α ω => combineDigitCoords ST V₀ H Lt ω α) (nondegenerate_family_iff.1 hWNondeg).1 (nondegenerate_family_iff.1 hLNondeg).1 hn1
        (fun α => (hLSpec α).trans hn3)
    have hExpansionLowerBound : ∀ B : SignedDigitExpansion, B.Is W → -(∑ α, s α * totalWeight5 sc.n
        (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scale10.e * sc.T ^ 2)) ≤ pairing2 wRealized (B.neg2 w.W) :=
      fun B hB => gram_signed_digits_ge_neg_weight_sum ST hσ hs hs₀ hq hz _ (nondegenerate_family_iff.1 hWNondeg).1 W B hB
    have hJointNormBound : norm2 ((uRealized ⊞₂ wRealized) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      weighted_sums_mix_rows_norm_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe2 hq hz (fun α ω => U ω α) hUNondeg2
        (fun α ω => translatedCoordinate (fun _ => ST.h) ST.D values4 W ω α) hWNondeg Z (Locality.nondegenerate_fst_of_pair hZU)
    have key := stage_bilinear_lower_bound_linear_approach hI p m (equivariant_polar_family_of_weights s') (interp_le_partition hs'₀) (fun E hE => mixRows_adaptedImage s' hE) evalMap hEqv hFixedPolar
      Z G Y₀ U values4 W hTripleNondeg hZU hUDet hVDet hWDetG heU he₀ hVFixed hPairFixed hGFixed hPolar hEZeroPolar hVPolar hJointInFixedPolar hSecondInFixedPolar κ κ' hSigmaAux hAuxSpec hSigmaU
      hAuxBound hSigmaSmulLifted hLiftedDistLeEta hWeightedSumDiff ho ho' hExpansionLowerBound hJointNormBound
    have hB : evalMap (fun ω => Z ω + κ (U ω, values4 ω)) = w.combinedApproximant J fun α ω => X ω α := by
      simp only [evalMap]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = mixRows w.W (fun α ω => correctedZ (w.galoisConjugateBasis component2) q ST.hU2 (fun _ => ST.h)
        ST.D (fun _ => π) Z U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', correctedZ]; abel
    have hR : (uRealized ⊞₂ lRealized) ⊞₂ s₀ • partitionValue w.W G = realizationPoint ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : norm2 (w.combinedApproximant J fun α ω => X ω α) ≤ 3 * sc.T :=
      norm_combinedApproximant_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe2 hq hz (fun α ω => X ω α) hX
    have hEtaNonneg : 0 ≤ η := dist_nonneg.trans hLiftedDistLeEta
    have hΦ : 0 ≤ entropyErrorBudget ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.scale10.e := ST.scale10.tPowInvPos
    have hScaleErrorNonneg : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST) := by positivity
    have hNormMulErrorBound : norm2 (w.combinedApproximant J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scale10.e + 20 * entropyErrorBudget ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) =
        ∑ α, s α * crossEnergy sc.n (S α).toBoundedStep (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          ∑ α, s α * totalWeight5 sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, hNormMulErrorBound]

end ZeroEstimates.Field.Quantitative2
