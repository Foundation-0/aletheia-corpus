/- Reading edition
Assuming an undefined hypothesis, gives a constant threshold beyond which prime-power
setups satisfy a pairing estimate with explicit error terms. The error is proportional to
sc.T⁻⁹ times the norm of the reduced vector.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.T.TransvectedModulusSelection
public import P.AuxiliaryBounds.S.SelectiveModulusSwap
public import P.AuxiliaryBounds.M.ModulusSelectionGramTransfer
public import P.AuxiliaryBounds.T.TransvectionGramIdentity
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem hLowerBound7 (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      K.IsAdmissibleProfileFamily AlgNumbers a → (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (pos hConstants2 : κ → ν), Function.Injective pos → Function.Injective hConstants2 → (∀ α β, pos α ≠ hConstants2 β) →
      (∀ α, Λ.part (hConstants2 α) = 0) →
    ∀ s : ℕ, underlyingPrime p ∣ s → (∀ α, s ∣ AlgNumbers (pos α) ∧ s ∣ AlgNumbers (hConstants2 α)) →
    ∀ (hpos : ∀ α, K.IsAdmissibleModulus2 (AlgNumbers (pos α))) (hft : ∀ α, K.IsAdmissibleModulus2 (AlgNumbers (hConstants2 α))),
      (∀ α, K.IsAdmissibleModulus2 (AlgNumbers (pos α) / s)) → (∀ α, ((AlgNumbers (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * AlgNumbers (hConstants2 α)) →
      (∀ α, (AlgNumbers (hConstants2 α) : ℝ) * K.Γ ≤ AlgNumbers (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      Uniform2 (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgNumbers (pos α) / 4) →
      pairing2 (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) fun α => X (hConstants2 α))) ≤
        pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) fun α => X (pos α)))
                 (w.restrictValue p (Λ.point2 (transvectSelectedRows w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * norm2 (w.restrictValue p (Λ.point2 X)) := by
  obtain ⟨c₂, hc₂⟩ := ModulusSelection2.dist_reduced_swap_le hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ _ _ _ X hX _ pos hConstants2 hFiniteType hLocallyFiniteType hdisj hHouseZero s hPs
    hs hpos hft hPosDiv2 hScaledLe13 hTauLe19 ω _ W hJointNondeg4 hSDvd _
  haveI : ∀ α, NeZero (AlgNumbers (pos α) / s) := fun α => ⟨(hPosDiv2 α).1⟩
  obtain ⟨X₀, Z, hXZero, hZProp, hIdentity, hpr⟩ := ModulusSelection2.transvected_family_nondegenerate_and_close w AlgNumbers X pos hConstants2 hFiniteType hLocallyFiniteType hdisj s hs ω W hJointNondeg4 hSDvd
  have hconj := ModulusSelection2.gram_eq_of_component_swap K Λ X hX hConstants2 hLocallyFiniteType hHouseZero hft X₀ hXZero
  have hshift := ModulusSelection2.gram_transvected_reduction_eq K Λ X pos hFiniteType hpos ω W hJointNondeg4
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have hPosRatioLe : ∀ α, AlgNumbers (pos α) / s * K.Γ ≤ 2 * AlgNumbers (hConstants2 α) := fun α => by exact_mod_cast hScaledLe13 α
  have hT : sc.T = cardBound ^ 30 := K.T_eq
  have hCardBoundLarge : (100 : ℝ) ≤ cardBound := K.cardBound_ge_hundred
  have hInvBetaLeTau : g.β⁻¹ ≤ sc.τ := K.hGood14.1.1.2
  have hTPowLeBeta : sc.T ^ c ≤ g.β := K.hGood14.1.2.2.2.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hP2 : 2 ≤ underlyingPrime p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ cardBound := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (underlyingPrime p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.prime_pow_card_le]
  have hΓ : (g.β * cardBound) ^ 3 ≤ (K.Γ : ℝ) := K.cube_le_gamma
  have hτ : ∀ α, Fintype.card w.D * (AlgNumbers (hConstants2 α) : ℝ) / AlgNumbers (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < AlgNumbers (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hAlgNonneg : (0 : ℝ) ≤ AlgNumbers (hConstants2 α) := by positivity
    rw [div_le_iff₀ hq]
    have hBetaCardGe : g.β * cardBound ≥ 100 := by nlinarith
    have hBetaCardCube : (g.β * cardBound) ^ 3 ≥ 4 * g.β * cardBound := by
      have : (g.β * cardBound) ^ 3 = (g.β * cardBound) * (g.β * cardBound) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < cardBound)]
    have hτ' : 4 * cardBound ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * cardBound) = 4 * cardBound := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * cardBound) ≤ sc.τ * K.Γ :=
        mul_le_mul hInvBetaLeTau (hBetaCardCube.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have hAtAlpha := hTauLe19 α
    have hTauNonneg : 0 ≤ sc.τ := le_trans (by positivity) hInvBetaLeTau
    nlinarith [mul_le_mul_of_nonneg_left hAtAlpha hTauNonneg, mul_le_mul_of_nonneg_right hd hAlgNonneg]
  have hPointMapNe : ∀ α, prob (fun o => w.galoisIntegerLift 1 (ModulusSelection2.transvectedFamily w X pos W α) o ≠
      w.galoisIntegerLift 1 (X₀ α) o + (s : 𝓞 L) * w.galoisIntegerLift 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) (ModulusSelection2.transvectedFamily w X pos W)))
      (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g cardBound σ p κ K (fun α => AlgNumbers (hConstants2 α)) (fun α => AlgNumbers (pos α)) hft hpos X₀
        (ModulusSelection2.transvectedFamily w X pos W) (fun α => AlgNumbers (pos α) / s) Z hPosDiv2 hPosRatioLe hZProp hIdentity 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g cardBound σ p κ K (fun α => AlgNumbers (hConstants2 α)) (fun α => AlgNumbers (pos α)) hft hpos X₀
        (ModulusSelection2.transvectedFamily w X pos W) (fun α => AlgNumbers (pos α) / s) Z hPosDiv2 hPosRatioLe hZProp hIdentity (s : 𝓞 L) ?_ ?_ hPointMapNe
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (algClosureZMod p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ AlgNumbers (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have hOneLePos : (1 : ℝ) ≤ AlgNumbers (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.galoisConjugateBasis 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have hLogPosLe : Real.log (AlgNumbers (pos α₁)) ≤ cardBound := by
          have h0 : 0 ≤ Real.log (AlgNumbers (pos α₁)) := Real.log_nonneg hOneLePos
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * AlgNumbers (pos α₁) := by
          have : (s : ℝ) ≤ AlgNumbers (pos α₁) := by exact_mod_cast hsq
          linarith
        have hHousePos : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * AlgNumbers (pos α₁)) :=
              Real.log_le_log hHousePos hle
          _ = Real.log 2 + Real.log (AlgNumbers (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + cardBound := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have hPowSq : (cardBound ^ 30) ^ 2 = cardBound ^ 60 := by ring
              rw [hT, hPowSq]
              have : cardBound ≤ cardBound ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + cardBound ≤ cardBound ^ 2 := by nlinarith
              have : cardBound ^ 2 ≤ cardBound ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, inner_comm _ (w.restrictValue p (Λ.point2 X))]
  have hab := abs_inner_sub_le_norm_mul_dist (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) X₀))
    (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) (ModulusSelection2.transvectedFamily w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ norm2 (w.restrictValue p (Λ.point2 X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound
