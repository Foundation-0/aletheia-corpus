/- Reading edition
Builds realization points from combined digit coordinates over number field values and
bounds their norms by s0 times square-root entropy terms, combining estimates for the
weighted pieces and partition elements.
-/

module
public import P.AuxiliaryBounds.S.StageNormBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field StageNormBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

def combineDigitCoords (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) (V₀ : SampleDomain → ∀ _ : σ, ResidueVector w.D (ST.h ^ 2))
    (H : SampleDomain → ∀ _ : σ, ResidueVector w.D ST.h) (Lt : SampleDomain → ∀ α, ResidueVector w.D (ST.D α)) :
    SampleDomain → ∀ α, ResidueVector w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def realizationPoint (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) (s₀ : ℝ≥0) (G : SampleDomain → ST.ResidueSpace) : w.W.M.F :=
  (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal)
        (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • partitionValue w.W G

def entropyErrorBudget (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) : ℝ :=
  entropyScale (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scale10.τ) ST.scale10.T

private theorem combinedCoords_nondegenerate (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) {G : SampleDomain → ST.ResidueSpace} (hG : Uniform2 G) :
    (Uniform2 fun ω α => (G ω).1 α) ∧
      Uniform2 fun ω α => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.ResidueSpace →
      (∀ α, ResidueVector w.D (ST.hU2 α)) × ((∀ α, ResidueVector w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ResidueVector w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, hLastEq⟩ := he
      subst hu hLastEq
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have hDivEq := congrArg (· / ST.D α) e1
        have hModEq := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at hDivEq
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at hModEq
        have hWitness := ZMod.val_injective _ hDivEq
        exact ⟨add_right_cancel hWitness, ZMod.val_injective _ hModEq⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [FactorizationScaleData.ResidueSpace, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := Locality.nondegenerate_comp_equiv hG (Equiv.ofBijective f hfb)
  exact ⟨Locality.nondegenerate_fst_of_pair hf, Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hf)⟩

theorem realizationPoint_eqv_polar_fixed (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (realizationPoint ST s₀) ∧ ∀ G : SampleDomain → ST.ResidueSpace, Uniform2 G → InFixedPolar (realizationPoint ST s₀ G) ∧ Invariant2 G (realizationPoint ST s₀ G) := by
  refine ⟨fun hForward G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := combinedCoords_nondegenerate ST hG
    have e1 := Setup2.weightedVanishingSum_eqv w ST.frameData5 (fun α => (s α).toNNReal) hForward (fun ω α => (G ω).1 α) hu
    have e2 := Setup2.weightedVanishingSum_eqv w ST.excluded (fun α => (s α).toNNReal) hForward
      (fun ω α => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold realizationPoint
    rw [smul_box2, smul_box2, smul_comm hForward s₀, smul_partitionElement hForward hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := combinedCoords_nondegenerate ST hG
    have hC := w.toLocalExpansionData.toExt.polar_weighted_box
    refine ⟨?_, ?_⟩
    · unfold realizationPoint
      exact hC.2.1 _ _ (hC.2.1 _ _ (Setup2.weightedVanishingSum_moment_zero w _ _ hu) (Setup2.weightedVanishingSum_moment_zero w _ _ hy))
        (hC.2.2 _ _ (polar_partitionElement hG.1))
    · unfold realizationPoint
      have h1 : Invariant2 G (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (Setup2.weightedVanishingSum_fixed w ST.frameData5 _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : Invariant2 G (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) fun α ω =>
          combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (Setup2.weightedVanishingSum_fixed w ST.excluded _ hy).mono fun ω ω' h => by funext α j; simp only [combineDigitCoords, h]
      have h3 : Invariant2 G (s₀ • partitionValue w.W G) := (stabilizer_fixed_closed_subcone G).1.smul _ _ (partitionElement_fixedByStabilizer hG.1)
      exact (stabilizer_fixed_closed_subcone G).1.box _ ((stabilizer_fixed_closed_subcone G).1.box _ h1 _ h2) _ h3

theorem norm_combinedApproximant_le (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : Uniform2 fun ω α => X α ω) :
    norm2 (w.combinedApproximant J X) ≤ 3 * sc.T := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  have hc : ∀ α, InFixedPolar ((J α).Y (X α)) ∧ Invariant2 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).outputNode (X α) ((nondegenerate_family_iff.mp hX).1 α), (J α).fix (X α) ((nondegenerate_family_iff.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := splitPowerCoordinates (h := w.toLocalExpansionData) hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hsq : norm2 (w.combinedApproximant J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold Setup2.combinedApproximant
    rw [hn]
    calc ∑ α, norm2 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := Setup2.VanishingWeights.norm_le_of_boundedBy w (J α) ((nondegenerate_family_iff.mp hX).1 α)
          have h0 := normOf_nonneg ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := normOf_nonneg (w.combinedApproximant J X)
  nlinarith

theorem norm_weightedVanishing_pair_le (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, SampleDomain → ResidueVector w.D (ST.hU2 α)) (hU : Uniform2 fun ω α => U α ω)
    (Y : ∀ α, SampleDomain → ResidueVector w.D (ST.D α * ST.h ^ 2)) (hY : Uniform2 fun ω α => Y α ω) :
    norm2 (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      norm2 (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    le_of_card_mul_le w (by linarith [one_le_log_size ST α]) (hq α)
  have hg : ∀ α (k : ℕ), crossEnergy ST.scale10.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.scale10.e * ST.scale10.T ≤ 2 * z :=
    fun α k => (self_pairing_add_error_le_two_log ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨norm_weighted_realization_le w ST.frameData5 hs' (fun α => hg α 0) U hU, norm_weighted_realization_le w ST.excluded hs' (fun α => hg α 1) Y hY⟩

theorem norm_full_realization_le (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe2 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (hOneLeOmega : ∀ α, 1 ≤ Ω α) {fiber3 : σ → Type} [∀ α, Fintype (fiber3 α)]
    [∀ α, Nonempty (fiber3 α)] [∀ α, DecidableEq (fiber3 α)] (hWitness : ∀ α, Real.log (Fintype.card (fiber3 α)) ≤ z)
    (X : SampleDomain → ∀ α, ResidueVector w.D (q α)) (Rx : SampleDomain → ∀ α, fiber3 α) (G : SampleDomain → ST.ResidueSpace)
    (hU : Uniform2 (pair2 (pair2 X Rx) G)) :
    norm2 ((coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.W
              (fun ω => (Ideal.Quotient.mk 𝔫 (w.galoisIntegerLift component2 (fun o => X o α) ω), coordinateQuotient2 (Ω α) (X ω α), Rx ω α))) ⊞₂
            realizationPoint ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      norm2 (realizationPoint ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : Uniform2 G := Locality.nondegenerate_snd_of_pair hU
  have hXR : Uniform2 (pair2 X Rx) := Locality.nondegenerate_fst_of_pair hU
  obtain ⟨hu, hy⟩ := combinedCoords_nondegenerate ST hG
  obtain ⟨ha, hb⟩ := norm_weightedVanishing_pair_le ST hImported4 hf hP hσ hs hs₀ hSZeroLe2 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := norm_residue_partition_le ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : norm2 (coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.galoisIntegerLift component2 (fun o => X o α) ω), coordinateQuotient2 (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    norm_weighted_partition_sum_le w hq hWitness hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (lift2 (w.galoisConjugateBasis component2) pr.1), coordinateQuotient2 (Ω α) pr.1, pr.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have hSqrtTwoLe : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hSZeroNonneg : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : norm2 (realizationPoint ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold realizationPoint
    have e1 := norm_from_zero_box_le
      (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal)
        (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • partitionValue w.W G)
    have e2 := norm_from_zero_box_le (w.weightedVanishingSum ST.frameData5 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal)
        (fun α ω => combineDigitCoords ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [normOf_smul] at e1
    rw [h2] at ha hb
    have hScaledPartitionNormLe : (s₀ : ℝ) * norm2 (partitionValue w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF hSZeroNonneg
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg hSZeroNonneg hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have hWeightedSumBound := norm_from_zero_box_le (coneSum Finset.univ fun α => (s α).toNNReal • partitionValue w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.galoisIntegerLift component2 (fun o => X o α) ω), coordinateQuotient2 (Ω α) (X ω α), Rx ω α)))
    (realizationPoint ST s₀ G)
  linarith

end ZeroEstimates.Field.Quantitative2
