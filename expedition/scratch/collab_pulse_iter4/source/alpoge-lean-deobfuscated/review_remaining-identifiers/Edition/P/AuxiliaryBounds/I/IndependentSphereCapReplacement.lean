/- Reading edition
Uses band approximants to obtain a replacement coordinate independent of the external
variable and remaining coordinates, with an explicit bound on the change after reduction.
-/

module
public import P.AuxiliaryBounds.S.SingleCoordinateReductionStability
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.A.AdmissibleModulusSelection
public import P.ZeroEstimates.I.IntegerLiftShiftProbability
public import P.ZeroEstimates.D.DependentModulusUpdates
public import P.ZeroEstimates.R.RandomizedBaseSplitCoupling
public import P.ZeroEstimates.I.IdealKernelShiftRecombination
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.IndependentCoordinateReplacement
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

theorem determined_by_of_eq_comp {Γ Δ : Type} {Y : SampleDomain → Δ} {Z : SampleDomain → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    determinedBy Y Z := by
  intro ω ω' hz
  rw [h, h, hz]

theorem nondegenerate_pair_swap {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {X : SampleDomain → A} {Y : SampleDomain → B} {Z : SampleDomain → C}
    (h : Uniform2 (pair2 (pair2 X Y) Z)) : Uniform2 (pair2 (pair2 X Z) Y) :=
  Locality.nondegenerate_comp_equiv h
    ((Equiv.prodAssoc A B C).trans
      ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C)).trans (Equiv.prodAssoc A C B).symm))

end ZeroEstimates.Field.Quantitative2.LowerBound.IndependentCoordinateReplacement

namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field
open ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3 ZeroEstimates.Field.Quantitative2.LowerBound.IndependentCoordinateReplacement

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_indep_coordinate_replacement (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsAdmissibleExtension N), (∀ α, K.IsAdmissibleModulus4 (N α)) →
    ∀ coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α), Uniform2 (fun o α => coordFamily2 α o) →
    ∀ {Δ : Type} (W : SampleDomain → Δ), Loc W →
      Indep (residueLiftMap p (coordFamily2 α₀)) (fun o => (W o, fun α : {α // α ≠ α₀} => coordFamily2 α o)) →
    ∃ L₀ : SampleDomain → ResidueVector w.D (N α₀), Uniform2 L₀ ∧ residueLiftMap p L₀ = residueLiftMap p (coordFamily2 α₀) ∧
      Indep L₀ (fun o => (W o, fun α : {α // α ≠ α₀} => coordFamily2 α o)) ∧
      dist (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α₀ L₀))) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2)) ≤
        6 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨cm, hCmSpec⟩ := dist_reduction_single_update_le hH
  refine ⟨max cm 1, fun c hc cF w sc g cardBound σ p κ _ _ K α₀ N _ hN hValid coordFamily2 hLAux Δ W hW hE => ?_⟩
  have mv := hCmSpec c (le_trans (le_max_left _ _) hc) cF w sc g cardBound σ p κ K α₀
  have hY : 1 ≤ sc.Y := by linarith [sc.seven_le_Y]
  obtain ⟨N₁, ρ, hsN, hSDvdN, hRadiusBound, hRadiusAux, hMBound, hNBound, hNOneDvd, hChannelAux, hRhoBound, hAuxSpec, hModelMZero, hSizeSpec, hScaleSpec, hLocalBound, hls, hModelAux⟩ :=
    exists_admissible_moduli_chain K (le_trans (le_max_right _ _) hc) (hValid α₀) hY
  haveI : NeZero N₁ := ⟨hChannelAux.1⟩
  haveI : NeZero ρ := ⟨hRhoBound.1⟩
  haveI : NeZero (N α₀ / K.Γ ^ 2) := ⟨hAuxSpec.1⟩
  haveI : NeZero (N₁ / K.Γ ^ 2) := ⟨Nat.pos_iff_ne_zero.1 hNBound⟩
  haveI hNeZero32 : ∀ α, NeZero (Function.update N α₀ N₁ α) := neZero_update_modulus N α₀ N₁
  have hS0 : ∀ α, K.IsAdmissibleModulus2 (N α) := fun α => K.admissible_of_strong_modulus (hValid α)
  have hS1 : ∀ α, K.IsAdmissibleModulus2 (Function.update N α₀ N₁ α) := by
    intro α
    by_cases h : α = α₀
    · subst h; rw [Function.update_self]; exact hChannelAux
    · rw [Function.update_of_ne h]; exact hS0 α
  have hA1 : K.U.IsAdmissibleExtension (Function.update N α₀ N₁) := K.extension_of_admissible_moduli hS1
  have hoff : ∀ α, α ≠ α₀ → N α = Function.update N α₀ N₁ α := fun α h => (Function.update_of_ne h _ _).symm
  have hsplit := nondegenerate_split_family α₀ hLAux
  obtain ⟨hNondegL, hOu, hLIndepOutside⟩ := nondegenerate_pair_iff.1 hsplit
  obtain ⟨R₁, hNondegROne, hROneIndepOutputs⟩ := exists_nondegenerate_indep (ResidueVector w.D (N₁ / K.Γ ^ 2)) hLAux.1
  have hROneIndepPair : Indep R₁ (pair2 (coordFamily2 α₀) (outsideOutputs coordFamily2 α₀)) :=
    hROneIndepOutputs.mono (Locality.factors_through_self _) (determined_by_of_eq_comp (fun t => (t α₀, fun α : {α // α ≠ α₀} => t α))
      fun _ => rfl)
  have hasc := hROneIndepPair.box_assoc2 hLIndepOutside
  have hOutputIndepROne : Indep (coordFamily2 α₀) R₁ :=
    (hROneIndepPair.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _)).symm
  have hPairIndepOutside : Indep (pair2 (coordFamily2 α₀) R₁) (outsideOutputs coordFamily2 α₀) :=
    hasc.1.mono (determined_by_of_eq_comp (fun t => (t.2, t.1)) fun _ => rfl) (Locality.factors_through_self _)
  set X₁ : SampleDomain → ResidueVector w.D N₁ := fun ω => splitLowDigits (K.Γ ^ 2) (N₁ := N₁) (coordFamily2 α₀ ω) (R₁ ω) with hX₁
  set combinedCopy : SampleDomain → ResidueVector w.D (N α₀ / K.Γ ^ 2) := fun ω => splitHighDigits (K.Γ ^ 2) (N₁ := N₁) (coordFamily2 α₀ ω) (R₁ ω) with hZRight
  obtain ⟨hNondegCombined, hCombinedIndepOutside⟩ := nondegenerate_indep_splitDigits hsN hSDvdN hNondegL hNondegROne hOutputIndepROne hPairIndepOutside
  set T1 := updateModulusFamily coordFamily2 α₀ X₁ with hOneLeT5
  have hNondegTOneCopy : Uniform2 fun o => ((fun α => T1 α o), combinedCopy o) :=
    nondegenerate_modulus_update_pair coordFamily2 α₀ (nondegenerate_pair_iff.2 ⟨hNondegCombined, hOu, hCombinedIndepOutside⟩)
  have hGammaSqImageZero : p.1.ι (σ • (((K.Γ ^ 2 : ℕ) : 𝓞 L))) = 0 := by
    obtain ⟨k, hk⟩ := K.gamma_is_prime_power
    have hOneLe29 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have h0 : p.1.ι (((p.1.P : ℕ) : 𝓞 L)) = 0 := RingHom.mem_ker.1 (natCast_mem_ker p.1.ι)
    have hP0 : (p.1.P : ℕ) ≠ 0 := p.1.P.2.ne_zero
    rw [K.frob, hk]
    simp only [underlyingPrime]
    rw [← pow_mul, Nat.cast_pow, map_pow, h0]
    simp [hOneLe29, hP0]
  have hCopyMismatchBound : prob (fun o => w.galoisIntegerLift 1 (coordFamily2 α₀) o ≠ w.galoisIntegerLift 1 (T1 α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 combinedCopy o) ≤
      sc.τ / 4 := by
    have e := integerLift_updateModulusFamily_self (w.galoisConjugateBasis 1) coordFamily2 α₀ X₁
    have hp := prob_splitDigits_lift_ne_le (w.galoisConjugateBasis 1) hsN hSDvdN hNondegL hNondegROne hOutputIndepROne
    refine le_trans (le_of_eq ?_) (hp.trans hScaleSpec)
    congr 1
    funext o
    rw [show w.galoisIntegerLift 1 (T1 α₀) o = lift2 (w.galoisConjugateBasis 1) (X₁ o) from congrFun e o]
  have dA := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff T1 coordFamily2
    (fun α h => (updateModulusFamily_heq_of_ne coordFamily2 α₀ X₁ h).symm) (N α₀ / K.Γ ^ 2) combinedCopy hAuxSpec (by rw [Function.update_self]; exact hModelMZero)
    hNondegTOneCopy hLAux _ hGammaSqImageZero hls hCopyMismatchBound
  obtain ⟨π, hPiMem, hPiHouseBound, hPiSpec⟩ := exists_uniform_representation w.toLocalExpansionData w.reduction8.short w.reduction8.hMZeroPos3 w.reduction8.initial_le p
    (by simpa [underlyingPrime] using K.threshold_lt_prime)
  have hπ' : Ideal.span {π, ((K.Γ ^ 2 : ℕ) : 𝓞 L)} = RingHom.ker p.1.ι := by
    obtain ⟨k, hk⟩ := K.gamma_is_prime_power
    have hOneLe29 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have := hPiSpec (k * 2) (by omega)
    rw [hk, ← pow_mul, Nat.cast_pow]
    exact this
  have hLocCombined : Loc (pair2 W (pair2 (fun o α => coordFamily2 α o) R₁)) := hW.pair2 (hLAux.1.pair2 hNondegROne.1)
  obtain ⟨freshPair, hNondegFresh, hFreshIndepCombined⟩ := exists_nondegenerate_indep (ResidueVector w.D ρ × ResidueVector w.D (N α₀ / K.Γ ^ 2)) hLocCombined
  set R : SampleDomain → ResidueVector w.D ρ := fun ω => (freshPair ω).1 with hR
  set Z' : SampleDomain → ResidueVector w.D (N α₀ / K.Γ ^ 2) := fun ω => (freshPair ω).2 with hZ'
  have hNondegRZ : Uniform2 (pair2 R Z') := hNondegFresh
  obtain ⟨hNondegR, hNondegZ, hIndepRZ⟩ := nondegenerate_pair_iff.1 hNondegRZ
  have hRIndepCombined : Indep R (pair2 W (pair2 (fun o α => coordFamily2 α o) R₁)) :=
    hFreshIndepCombined.mono (determined_by_of_eq_comp (fun t => t.1) fun _ => rfl) (Locality.factors_through_self _)
  have hCombinedRIndepZ : Indep (pair2 (pair2 W (pair2 (fun o α => coordFamily2 α o) R₁)) R) Z' :=
    ((show Indep (pair2 W (pair2 (fun o α => coordFamily2 α o) R₁)) (pair2 R Z') from hFreshIndepCombined.symm).box_assoc2 hIndepRZ).1
  set X₂ : SampleDomain → ResidueVector w.D N₁ := fun ω => shiftByElement (w.galoisConjugateBasis 1) (X₁ ω) (π * lift2 (w.galoisConjugateBasis 1) (R ω)) with hX₂
  have hXOneIndepOutside : Indep X₁ (outsideOutputs coordFamily2 α₀) := hCombinedIndepOutside.mono (Locality.fst_factors_through_pair _ _) (Locality.factors_through_self _)
  have hNondegXOneOutside : Uniform2 (pair2 X₁ (outsideOutputs coordFamily2 α₀)) := nondegenerate_pair_iff.2 ⟨Locality.nondegenerate_fst_of_pair hNondegCombined, hOu, hXOneIndepOutside⟩
  have hQR : Indep (pair2 X₁ (outsideOutputs coordFamily2 α₀)) R :=
    (hRIndepCombined.mono (Locality.factors_through_self _)
      (determined_by_of_eq_comp (fun b => (splitLowDigits (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2,
        fun α : {α // α ≠ α₀} => b.2.1 α)) fun _ => rfl)).symm
  have hNondegXTwoOutside : Uniform2 (pair2 X₂ (outsideOutputs coordFamily2 α₀)) :=
    (Indep.shearMatrix hNondegXOneOutside hQR fun r => Equiv.prodCongr
      (Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) N₁ (π * lift2 (w.galoisConjugateBasis 1) r))) (Equiv.refl _)).1
  have hNondegTOneR : Uniform2 fun o => ((fun α => T1 α o), R o) :=
    nondegenerate_modulus_update_pair coordFamily2 α₀ (nondegenerate_pair_swap (nondegenerate_pair_iff.2 ⟨hNondegXOneOutside, hNondegR, hQR⟩))
  set updatedOutputs := updateModulusFamily coordFamily2 α₀ X₂ with hTSqLe6
  have hNondegUpdatedOutputs : Uniform2 fun o α => updatedOutputs α o := nondegenerate_modulus_update coordFamily2 α₀ hNondegXTwoOutside
  have hPiImageZero : p.1.ι (σ • π) = 0 := by
    rw [K.frob, RingHom.mem_ker.1 hPiMem]
    exact zero_pow p.1.P.2.ne_zero
  have hLogHousePiLeTSq : Real.log (1 + NumberField.house (π : L)) ≤ sc.T ^ 2 := by
    refine le_trans (Real.log_le_log (by linarith [NumberField.house_nonneg (π : L)]) ?_) hModelAux
    have : NumberField.house (π : L) ≤ w.supportedSet * (underlyingPrime p : ℕ) := by simpa [underlyingPrime] using hPiHouseBound
    linarith
  have hBoxParamNonneg : 0 ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hB : ∀ ω j, |(((w.galoisConjugateBasis 1).repr (π * lift2 (w.galoisConjugateBasis 1) (R ω)) j : ℤ) : ℝ)| ≤
      w.supportedSet * ((w.supportedSet * (underlyingPrime p : ℕ)) * (w.supportedSet * Fintype.card w.D * ρ)) := by
    intro ω j
    have h1 := (w.reduction8.house 1 (π * lift2 (w.galoisConjugateBasis 1) (R ω))).1 j
    have h2 : NumberField.house (((π * lift2 (w.galoisConjugateBasis 1) (R ω) : 𝓞 L)) : L) ≤
        NumberField.house (π : L) * NumberField.house ((lift2 (w.galoisConjugateBasis 1) (R ω) : 𝓞 L) : L) := by
      push_cast
      exact NumberField.house_mul_le _ _
    have h3 := Setup2.house_integerLift_le w 1 (R ω)
    have hHousePiBound : NumberField.house (π : L) ≤ w.supportedSet * (underlyingPrime p : ℕ) := by simpa [underlyingPrime] using hPiHouseBound
    have h4 : NumberField.house (π : L) * NumberField.house ((lift2 (w.galoisConjugateBasis 1) (R ω) : 𝓞 L) : L) ≤
        (w.supportedSet * (underlyingPrime p : ℕ)) * (w.supportedSet * Fintype.card w.D * ρ) :=
      mul_le_mul hHousePiBound h3 (NumberField.house_nonneg _) (by positivity)
    calc _ ≤ w.supportedSet * NumberField.house (((π * lift2 (w.galoisConjugateBasis 1) (R ω) : 𝓞 L)) : L) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h4) hBoxParamNonneg
  have hXOneIndepScaledR : Indep X₁ fun ω => π * lift2 (w.galoisConjugateBasis 1) (R ω) :=
    hRIndepCombined.symm.mono (determined_by_of_eq_comp (fun b => splitLowDigits (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2) fun _ => rfl)
      (determined_by_of_eq_comp (fun r => π * lift2 (w.galoisConjugateBasis 1) r) fun _ => rfl)
  have hPiMismatchLeQuarterTau : prob (fun o => w.galoisIntegerLift 1 (updatedOutputs α₀) o ≠ w.galoisIntegerLift 1 (T1 α₀) o + π * w.galoisIntegerLift 1 R o) ≤ sc.τ / 4 := by
    have e1 := integerLift_updateModulusFamily_self (w.galoisConjugateBasis 1) coordFamily2 α₀ X₁
    have e2 := integerLift_updateModulusFamily_self (w.galoisConjugateBasis 1) coordFamily2 α₀ X₂
    have hp := ModulusSelection3.prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) (Locality.nondegenerate_fst_of_pair hNondegCombined) hXOneIndepScaledR hB
    refine le_trans (le_of_eq ?_) (hp.trans hLocalBound)
    congr 1
    funext o
    rw [show w.galoisIntegerLift 1 (T1 α₀) o = lift2 (w.galoisConjugateBasis 1) (X₁ o) from congrFun e1 o,
      show w.galoisIntegerLift 1 (updatedOutputs α₀) o = lift2 (w.galoisConjugateBasis 1) (X₂ o) from congrFun e2 o]
  have hUpdatedComparison := mv (Function.update N α₀ N₁) (Function.update N α₀ N₁) hA1 hA1 hS1 hS1 (fun α _ => rfl) T1 updatedOutputs
    (fun α h => (updateModulusFamily_heq_of_ne coordFamily2 α₀ X₂ h).trans (updateModulusFamily_heq_of_ne coordFamily2 α₀ X₁ h).symm) ρ R hRhoBound
    (by rw [Function.update_self]; exact hSizeSpec) hNondegTOneR hNondegUpdatedOutputs π hPiImageZero hLogHousePiLeTSq hPiMismatchLeQuarterTau
  have hNM : N α₀ = K.Γ ^ 2 * (N α₀ / K.Γ ^ 2) := (Nat.mul_div_cancel' hsN).symm
  have hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) = (((coordFamily2 α₀ ω j).val : ℕ) : ZMod (K.Γ ^ 2)) :=
    fun ω j => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (splitLowDigits_val_mod hsN hSDvdN _ _ j)
  set L₀ : SampleDomain → ResidueVector w.D (N α₀) := fun ω => combineShiftMod (w.galoisConjugateBasis 1) π (K.Γ ^ 2) (N α₀) (X₁ ω) (R ω) (Z' ω) with hLogEstimate
  have hi : Indep (fun ω => (R ω, Z' ω))
      (fun ω => ((W ω, fun α : {α // α ≠ α₀} => coordFamily2 α ω), coordFamily2 α₀ ω, X₁ ω)) :=
    hFreshIndepCombined.mono (determined_by_of_eq_comp (fun t => (t.1, t.2)) fun _ => rfl)
      (determined_by_of_eq_comp (fun b => ((b.1, fun α : {α // α ≠ α₀} => b.2.1 α), b.2.1 α₀,
        splitLowDigits (K.Γ ^ 2) (N₁ := N₁) (b.2.1 α₀) b.2.2)) fun _ => rfl)
  obtain ⟨hReductionSpec, hReductionAux⟩ := nondegenerate_indep_combineShiftMod p.1.ι (w.galoisConjugateBasis 1) hπ' hNM hSDvdN hRadiusBound hNondegL hX hNondegRZ hE.2.1 hi hE
  have hNondegLZeroOutside : Uniform2 (pair2 L₀ (outsideOutputs coordFamily2 α₀)) :=
    nondegenerate_pair_iff.2 ⟨hReductionSpec, hOu, hReductionAux.mono (Locality.factors_through_self _) (Locality.snd_factors_through_pair W _)⟩
  have hNondegLZeroUpdate := nondegenerate_update_of_injective coordFamily2 α₀ hNondegLZeroOutside
  have hXTwoOutsideIndepZ : Indep (pair2 X₂ (outsideOutputs coordFamily2 α₀)) Z' :=
    hCombinedRIndepZ.mono (determined_by_of_eq_comp (fun v => (shiftByElement (w.galoisConjugateBasis 1) (splitLowDigits (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2)
      (π * lift2 (w.galoisConjugateBasis 1) v.2), fun α : {α // α ≠ α₀} => v.1.2.1 α)) fun _ => rfl) (Locality.factors_through_self _)
  have hNondegUpdatedZ : Uniform2 fun o => ((fun α => updatedOutputs α o), Z' o) :=
    nondegenerate_modulus_update_pair coordFamily2 α₀ (nondegenerate_pair_swap (nondegenerate_pair_iff.2 ⟨hNondegXTwoOutside, hNondegZ, hXTwoOutsideIndepZ⟩))
  have hZIndepXOneR : Indep Z' fun ω => (X₁ ω, R ω) :=
    (hCombinedRIndepZ.mono (determined_by_of_eq_comp (fun v => (splitLowDigits (K.Γ ^ 2) (N₁ := N₁) (v.1.2.1 α₀) v.1.2.2, v.2)) fun _ => rfl)
      (Locality.factors_through_self _)).symm
  have hLZeroMismatchBound : prob (fun o => w.galoisIntegerLift 1 (Function.update coordFamily2 α₀ L₀ α₀) o ≠
      w.galoisIntegerLift 1 (updatedOutputs α₀) o + ((K.Γ ^ 2 : ℕ) : 𝓞 L) * w.galoisIntegerLift 1 Z' o) ≤ sc.τ / 4 := by
    have e2 := integerLift_updateModulusFamily_self (w.galoisConjugateBasis 1) coordFamily2 α₀ X₂
    have hp := prob_combineShiftMod_lift_ne_le (w.galoisConjugateBasis 1) π hNM hSDvdN hNondegZ hZIndepXOneR
    refine le_trans (le_of_eq ?_) (hp.trans hScaleSpec)
    congr 1
    funext o
    rw [Function.update_self, show w.galoisIntegerLift 1 (updatedOutputs α₀) o = lift2 (w.galoisConjugateBasis 1) (X₂ o) from congrFun e2 o]
  have hLZeroComparison := mv (Function.update N α₀ N₁) N hA1 hN hS1 hS0 hoff updatedOutputs (Function.update coordFamily2 α₀ L₀)
    (fun α h => by rw [Function.update_of_ne h]; exact (updateModulusFamily_heq_of_ne coordFamily2 α₀ X₂ h).symm) (N α₀ / K.Γ ^ 2) Z' hAuxSpec
    (by rw [Function.update_self]; exact hModelMZero) hNondegUpdatedZ hNondegLZeroUpdate _ hGammaSqImageZero hls hLZeroMismatchBound
  refine ⟨L₀, hReductionSpec, ?_, hReductionAux, ?_⟩
  · funext o
    exact map_integerLift_combineShiftMod p.1.ι (w.galoisConjugateBasis 1) hπ' hNM hSDvdN (hX o) (R o) (Z' o)
  · have t1 := dist_triangle (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α₀ L₀)))
      (w.restrictValue p (K.U.sumAdmissibleExtensions (Function.update N α₀ N₁) hA1 updatedOutputs)) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2))
    have t2 := dist_triangle (w.restrictValue p (K.U.sumAdmissibleExtensions (Function.update N α₀ N₁) hA1 updatedOutputs))
      (w.restrictValue p (K.U.sumAdmissibleExtensions (Function.update N α₀ N₁) hA1 T1)) (w.restrictValue p (K.U.sumAdmissibleExtensions N hN coordFamily2))
    rw [dist_comm] at dA
    linarith

end ZeroEstimates.Field.Quantitative2.LowerBound
