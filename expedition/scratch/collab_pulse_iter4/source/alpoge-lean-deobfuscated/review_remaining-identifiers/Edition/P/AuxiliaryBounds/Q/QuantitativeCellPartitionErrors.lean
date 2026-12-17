/- Reading edition
Establishes monotonicity of an entropy error bound and controls scale-dependent errors in
a quantitative estimate involving residue classes and optional cell codes.
-/

module
public import P.AuxiliaryBounds.D.DigitRealizationNormBounds
public import P.AuxiliaryBounds.S.StageFactorMixedLowerBound
public import P.AuxiliaryBounds.V.VanishingWeightApproximantEstimates
public import P.AuxiliaryBounds.R.ResidueDigitEncoding
public import P.AuxiliaryBounds.D.DeterminedByEntropyLemmas
public import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

namespace CellPartitionEstimates

theorem entropy_error_mono_right {τ L L' : ℝ} (hτ : 0 ≤ τ) (hLLe6 : L ≤ L') : entropyScale τ L ≤ entropyScale τ L' := by
  unfold entropyScale
  apply Real.sqrt_le_sqrt
  linarith [mul_le_mul_of_nonneg_left hLLe6 hτ]

theorem cell_scale_error_le {T c D q Ω normRoot h : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ c) (hLeT5 : c ≤ T) (hOneLeDeg : 1 ≤ normRoot)
    (hh : T ^ 40 ≤ h) (hq : T ^ 3 * h * D * T ^ 41 ≤ q) (hD0 : 0 < D) (hPos22 : T ^ 50 * normRoot ≤ Ω)
    (hOmegaLeD2 : Ω * T ^ 50 ≤ D) :
    10 * c ^ 5 * (T * D / q + T * (Ω + normRoot) / D + normRoot / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT16 : 1 ≤ T := by linarith
  have hTPowFortyFivePos : 0 < T ^ 45 := pow_pos hTPos4 45
  have hTPowFortyPos : 0 < T ^ 40 := pow_pos hTPos4 40
  have hTPowFiftyPos : 0 < T ^ 50 := pow_pos hTPos4 50
  have hOmegaPos2 : 0 < Ω := lt_of_lt_of_le (by positivity) hPos22
  have hQPos : 0 < q := lt_of_lt_of_le (by have : 0 < h := lt_of_lt_of_le hTPowFortyPos hh; positivity) hq
  have e1 : T * D / q ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ hTPowFortyFivePos]
    have a : T * T ^ 45 ≤ T ^ 3 * h * T ^ 41 := by
      calc T * T ^ 45 = T ^ 46 := by ring
        _ ≤ T ^ 84 := pow_le_pow_right₀ hOneLeT16 (by norm_num)
        _ = T ^ 3 * T ^ 40 * T ^ 41 := by ring
        _ ≤ T ^ 3 * h * T ^ 41 := by gcongr
    have b : T * D * T ^ 45 ≤ T ^ 3 * h * D * T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a hD0.le
      linarith [show T * D * T ^ 45 = T * T ^ 45 * D by ring, show T ^ 3 * h * D * T ^ 41 = T ^ 3 * h * T ^ 41 * D by ring]
    linarith
  have hFactorLeOmega : normRoot ≤ Ω := by
    have : normRoot ≤ T ^ 50 * normRoot := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hOneLeT16)
    linarith
  have e2 : T * (Ω + normRoot) / D ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hTPowFortyFivePos]
    have a : T * (Ω + normRoot) * T ^ 45 ≤ 2 * Ω * T ^ 46 := by
      have := mul_le_mul_of_nonneg_right (show Ω + normRoot ≤ 2 * Ω by linarith) (pow_pos hTPos4 46).le
      linarith [show T * (Ω + normRoot) * T ^ 45 = (Ω + normRoot) * T ^ 46 by ring, show 2 * Ω * T ^ 46 = 2 * Ω * T ^ 46 by ring]
    have b : 2 * T ^ 46 ≤ T ^ 50 := by
      have : T ^ 50 = T ^ 4 * T ^ 46 := by ring
      have h4 : (2 : ℝ) ≤ T ^ 4 := by nlinarith [one_le_pow₀ (n := 3) hOneLeT16, pow_succ T 3]
      nlinarith [pow_pos hTPos4 46]
    have c := mul_le_mul_of_nonneg_left b hOmegaPos2.le
    linarith [show Ω * (2 * T ^ 46) = 2 * Ω * T ^ 46 by ring]
  have hFactorDivOmegaLeInvTPow : normRoot / Ω ≤ (T ^ 45)⁻¹ := by
    rw [div_le_iff₀ hOmegaPos2, inv_mul_eq_div, le_div_iff₀ hTPowFortyFivePos]
    have : T ^ 45 ≤ T ^ 50 := pow_le_pow_right₀ hOneLeT16 (by norm_num)
    nlinarith
  have hCFifthLeTFifth : c ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ (by linarith) hLeT5 5
  have hs : 0 ≤ T * D / q + T * (Ω + normRoot) / D + normRoot / Ω := by positivity
  have k : T ^ 5 * (T ^ 45)⁻¹ = (T ^ 40)⁻¹ := by
    field_simp
  calc 10 * c ^ 5 * (T * D / q + T * (Ω + normRoot) / D + normRoot / Ω)
      ≤ 10 * T ^ 5 * (T * D / q + T * (Ω + normRoot) / D + normRoot / Ω) := by gcongr
    _ ≤ 10 * T ^ 5 * (3 * (T ^ 45)⁻¹) := by gcongr; linarith
    _ = 30 * (T ^ 5 * (T ^ 45)⁻¹) := by ring
    _ = 30 * (T ^ 40)⁻¹ := by rw [k]

end CellPartitionEstimates

open CellPartitionEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem residue_cell_partition_estimate (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) (hc : w.supportedSet ≤ sc.T)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (π : 𝓞 L) (hIotaEq4 : p.1.ι π = 0) (hPiNe4 : π ≠ 0) (hHouseLe7 : NumberField.house (π : L) ≤ sc.T)
    (hHouseInvLe2 : NumberField.house ((π : L)⁻¹) ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (hIdealNeZero : 𝔫 ≠ ⊥) (hCongruence : 𝔫 ≤ Ideal.span {π})
    (Ω : σ → ℕ) (hOneLeOmega : ∀ α, 1 ≤ Ω α)
    (hPos22 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α)
    (hOmegaLeD2 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α)
    {fiber3 : σ → Type} [∀ α, Fintype (fiber3 α)] [∀ α, Nonempty (fiber3 α)] [∀ α, DecidableEq (fiber3 α)]
    (hWitness : ∀ α, Real.log (Fintype.card (fiber3 α)) ≤ z)
    (X : SampleDomain → ∀ α, ResidueVector w.D (q α)) (Rx : SampleDomain → ∀ α, fiber3 α) (G : SampleDomain → ST.ResidueSpace)
    (Y₀ : SampleDomain → ∀ α, ResidueVector w.D (ST.D α)) (X'' : SampleDomain → ∀ α, ResidueVector w.D (q α))
    (hU : Uniform2 (pair2 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - coordReduce (w.galoisConjugateBasis component2) (q α) (π * lift2 (w.galoisConjugateBasis component2) (Y₀ ω α))) :
    (w.stageFactor p).b (w.combinedApproximant J fun α ω => X ω α)
        ((w.stageFactor p).nu2 (mixRows w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          realizationPoint ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.scale10.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.stageFactor p).b (w.combinedApproximant J fun α ω => X ω α)
        ((w.stageFactor p).nu2 ((coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.W
          (fun ω => (Ideal.Quotient.mk 𝔫 (w.galoisIntegerLift component2 (fun o => X o α) ω), coordinateQuotient2 (Ω α) (X ω α), Rx ω α))) ⊞₂
          realizationPoint ST s₀ G)) := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeT16 : (1 : ℝ) ≤ sc.T := by linarith
  set b := w.galoisConjugateBasis component2 with hbDef
  have hb : IntegralBasisBounds2 b w.supportedSet := w.reduction8.conjugate_basis_bound component2
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set normRoot : ℝ := (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) with hNormOne7
  have hOneLeDeg : 1 ≤ normRoot := by
    apply Real.one_le_rpow _ (by positivity)
    have : Ideal.absNorm 𝔫 ≠ 0 := fun h0 => hIdealNeZero (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hNondegTriple : Uniform2 fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hU
  have hG : Uniform2 G := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hU
  have hNondegPair : ∀ α, Uniform2 (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair
      (((nondegenerate_family_iff (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp hNondegTriple).1 α)
  let e : (∀ α, (ResidueVector w.D (q α) × ResidueVector w.D (ST.D α)) × fiber3 α) ≃
      (∀ α, ResidueVector w.D (q α)) × (∀ α, ResidueVector w.D (ST.D α) × fiber3 α) :=
    { toFun := fun f => (fun α => (f α).1.1 - coordReduce b (q α) (π * lift2 b (f α).1.2), fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + coordReduce b (q α) (π * lift2 b (g.2 α).1), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have hNondegX : Uniform2 fun ω α => X ω α := by
    have h2 := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hNondegTriple e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        pair2 (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, pair2, hX, b]
    rw [h3] at h2
    exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair h2
  have hNondegCoord : ∀ α, Uniform2 fun ω => X ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => X ω α)).mp hNondegX).1 α
  have hExistsCYPrime : ∀ α, ∃ (C : SampleDomain → ℕ) (Y' : SampleDomain → ResidueVector w.D (ST.D α)),
      determinedBy C (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) ∧ Indep C (fun ω => X'' ω α) ∧
      determinedBy Y' (pair2 (fun ω => X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α))) (fun ω => Y₀ ω α)) ∧
      determinedBy (fun ω => Y₀ ω α) (pair2 (fun ω => X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α))) Y') ∧
      Uniform2 (pair2 (fun ω => X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α))) Y') ∧
      ∃ (f : ResidueVector w.D (q α) × ℕ → ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × ResidueVector w.D (ST.D α))
        (g : ((𝓞 L ⧸ 𝔫) × (w.D → ℕ)) × ResidueVector w.D (ST.D α) → ResidueVector w.D (q α) × ℕ),
        prob (fun ω => f (X'' ω α, C ω) ≠ (residueDigitPair b 𝔫 (Ω α) (X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α))), Y' ω)) ≤
          10 * w.supportedSet ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + normRoot) / ST.D α + normRoot / Ω α) ∧
        prob (fun ω => g (residueDigitPair b 𝔫 (Ω α) (X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α))), Y' ω) ≠ (X'' ω α, C ω)) ≤
          10 * w.supportedSet ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + normRoot) / ST.D α + normRoot / Ω α) :=
    fun α => residueDigit_encoding_bound hb hPiNe4 hIdealNeZero hCongruence le_rfl hOneLeDeg hHouseLe7 hHouseInvLe2 (hOneLeOmega α) (hNondegPair α)
  choose C Y' hCf hOneLeC10 hYSpec25 hYFactor hXYNondeg cf cg hcf hcg using hExistsCYPrime
  have hτ : ∀ α, 10 * w.supportedSet ^ 5 * (sc.T * (ST.D α : ℝ) / q α + sc.T * ((Ω α : ℝ) + normRoot) / ST.D α + normRoot / Ω α) ≤
      30 * (sc.T ^ 40)⁻¹ := fun α =>
    cell_scale_error_le hT hb.one_le hc hOneLeDeg
      ((pow_le_pow_right₀ hOneLeT16 (by norm_num : 40 ≤ 41)).trans (by exact_mod_cast ST.hTPowLe15)) (ST.hScaledDLeQ2 α) (Nat.cast_pos.mpr (NeZero.pos _)) (hPos22 α) (hOmegaLeD2 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hThirtyMulInvTPowNonneg : 0 ≤ 30 * (sc.T ^ 40)⁻¹ := by positivity
  have hqPos : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hDPos : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hDLeQ : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.hScaledDLeQ2 α
    have hOneLeH : (1 : ℝ) ≤ ST.h := (one_le_pow₀ hOneLeT16).trans ST.hTPowLe15
    have a1 : (1 : ℝ) ≤ sc.T ^ 3 * ST.h * sc.T ^ 41 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeT16) hOneLeH) (one_le_pow₀ hOneLeT16)
    have : (ST.D α : ℝ) ≤ sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by
      have := mul_le_mul_of_nonneg_right a1 (hDPos α).le
      linarith [show sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 = sc.T ^ 3 * ST.h * sc.T ^ 41 * ST.D α by ring]
    linarith
  have hDNonneg : 0 ≤ d := by positivity
  have hLogQNonneg : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hLogDNonneg : ∀ α, 0 ≤ Real.log (ST.D α) := fun α => Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have hWeightedLogSumLeTwoT : ∀ α, d * Real.log (q α) + d * Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (hDPos α) (hDLeQ α)
    have a' := mul_le_mul_of_nonneg_left a hDNonneg
    linarith [hq α]
  let residueCountPair : ∀ α, SampleDomain → (𝓞 L ⧸ 𝔫) × (w.D → ℕ) := fun α ω =>
    (Ideal.Quotient.mk 𝔫 (lift2 b (X ω α)), coordinateQuotient2 (Ω α) (X ω α))
  have hφ : ∀ α, dist (partitionValue w.W (pair2 (fun ω => X'' ω α) (C α))) (partitionValue w.W (pair2 (residueCountPair α) (Y' α))) ≤
      2 * entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have hcd := reduced_digit_entropy_le w.W b 𝔫 π (hNondegPair α) (C α) (Y' α) (hCf α) (hYSpec25 α) hτ2 (cf α) (cg α)
      ((hcf α).trans (hτ α)) ((hcg α).trans (hτ α))
    have hResidueCountPairEq : residueCountPair α = fun ω => (Ideal.Quotient.mk 𝔫 (lift2 b (X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α)))),
        coordinateQuotient2 (Ω α) (X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α)))) := by
      funext ω; simp only [residueCountPair, hX, b]
    rw [hResidueCountPairEq]
    refine hcd.trans (mul_le_mul_of_nonneg_left (entropy_error_mono_right hThirtyMulInvTPowNonneg (hWeightedLogSumLeTwoT α)) (by norm_num))
  have hWeightEq : w.combinedApproximant ST.firstMap (fun α ω => X ω α) = w.combinedApproximant J (fun α ω => X ω α) := by
    simp only [Setup2.combinedApproximant, ST.spec2]
  have hWeightOne : w.weightedVanishingSum J (fun _ => 1) (fun α ω => X ω α) = w.combinedApproximant J (fun α ω => X ω α) := by
    simp only [Setup2.weightedVanishingSum, Setup2.combinedApproximant, one_smul]
  have hy0 : InFixedPolar (w.combinedApproximant J (fun α ω => X ω α)) := hWeightOne ▸ w.weightedVanishingSum_moment_zero J (fun _ => 1) hNondegX
  have hy : Invariant2 (fun ω α => X ω α) (w.combinedApproximant J (fun α ω => X ω α)) := hWeightOne ▸ w.weightedVanishingSum_fixed J (fun _ => 1) hNondegX
  have hNormLe : norm2 (w.combinedApproximant J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    norm_combinedApproximant_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe2 hq hz (fun α ω => X ω α) hNondegX
  have hErrNonneg : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.scale10.e * sc.T := by
    rw [ST.e'']; positivity
  have hWLeST : w.supportedSet ≤ ST.scale10.T := by rw [ST.hFieldsEq.2.2.2.2]; linarith
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.scale10.e * sc.T) ≤
      pairing2 (w.combinedApproximant J (fun α ω => X ω α)) (partitionValue w.W (C α)) := by
    intro α
    have hLocC : Loc (C α) := (hNondegPair α).1.of_determined (hCf α)
    have hH : H (C α) ≤ ST.scale10.T := by
      have a1 := entropy_le_of_measurable (hNondegPair α).1 (hCf α)
      have a2 := (hNondegPair α).H
      rw [a2] at a1
      rw [ST.hFieldsEq.2.2.2.2]
      have a3 : Real.log (Fintype.card (ResidueVector w.D (q α) × ResidueVector w.D (ST.D α)) : ℝ) =
          d * Real.log (q α) + d * Real.log (ST.D α) := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
          Nat.cast_mul, Nat.cast_pow]
        rw [Real.log_mul (pow_ne_zero _ (hqPos α).ne') (pow_ne_zero _ (hDPos α).ne'), Real.log_pow, Real.log_pow]
      have := hWeightedLogSumLeTwoT α
      linarith
    have := w.combined_approximant_gram_lower ST.firstMap hWLeST (fun α ω => X ω α) hNondegCoord (C α) hLocC hH
    rw [hWeightEq, ST.hFieldsEq.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (realizationPoint_eqv_polar_fixed ST s₀).2 G hG
  have hI : AdaptedPathDistanceIdentity w.toLocalExpansionData := adapted_path_distance_identity w.toLocalExpansionData
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - coordReduce b (q α) (π * lift2 b (Y₀ ω α)) :=
    fun α => funext fun ω => hX ω α
  have hXY : ∀ α, Uniform2 (pair2 (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact hXYNondeg α
  have hDetPair : ∀ α, determinedBy (pair2 (fun ω => X ω α) (Y' α)) (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], hYSpec25 α ω ω' ?_⟩
    simp only [pair2, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have hDetPairRev : ∀ α, determinedBy (pair2 (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (pair2 (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := hYFactor α ω ω' (by
      simp only [pair2, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + coordReduce b (q α) (π * lift2 b (Y₀ ω α)) := by rw [hX]; abel
      _ = X ω' α + coordReduce b (q α) (π * lift2 b (Y₀ ω' α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; abel
  have hDetX : ∀ α, determinedBy (residueCountPair α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [residueCountPair] at h ⊢
    simp only [h]
  have key := stage_factor_lower_bound_mixed_rows hI p (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) C residueCountPair G hU hCf hOneLeC10 hXY hDetPair hDetPairRev hDetX hφ hy0 hy hErrNonneg ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have hWeightedPairEq : mixRows w.W (fun α => pair2 (residueCountPair α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.W
        (fun ω => (Ideal.Quotient.mk 𝔫 (w.galoisIntegerLift component2 (fun o => X o α) ω), coordinateQuotient2 (Ω α) (X ω α), Rx ω α)) := by
    unfold mixRows
    congr 1; funext α; congr 1
    exact partitionElement_eq_of_refines (fun ω ω' h => by simp only [pair2, residueCountPair, Prod.mk.injEq, Setup2.galoisIntegerLift, b] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pair2, residueCountPair, Prod.mk.injEq, Setup2.galoisIntegerLift, b] at h ⊢; tauto)
  rw [hWeightedPairEq] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ entropyScale (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right hNormLe hK
  linarith

end ZeroEstimates.Field.Quantitative2
