/- Reading edition
Shows that for large enough constants the main height setup admits parameter choices whose
reduced residue mixture norm is bounded and whose entropy and error contributions are
small.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.ResidueMixtureNormBound
public import P.AuxiliaryBounds.R.ResidueCardinalityLogBound
public import P.AuxiliaryBounds.C.ConeMassDigitDecomposition
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_height_parameter_bounds :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    ∀ (filtrationData : SignedDigitExpansion), filtrationData.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      norm2 (filtrationData.top (w.A.res p.1.P)) ≤ cardBound ^ 2 ∧ norm2 (reducedResidueMixture w p X pos t) ≤ cardBound ∧
        100 * sc.e * (3 * cardBound ^ 3 + cardBound ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * entropyScale (sc.τ / 4) sc.T) * (2 * cardBound ^ 3 + cardBound ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG filtrationData hScale t ht
  have hHundredLeCard : (100 : ℝ) ≤ cardBound := K.cardBound_ge_hundred
  have hCardPos : (0 : ℝ) < cardBound := by linarith
  have hOneLeCard : (1 : ℝ) ≤ cardBound := by linarith
  have hTEqPow : sc.T = cardBound ^ 30 := K.T_eq
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ cardBound := K.card
  have he0 : 0 < sc.e := sc.tPowInvPos
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.hGood14.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have hHundredPowLe : (100 : ℝ) ^ 26 ≤ cardBound ^ 26 := pow_le_pow_left₀ (by norm_num) hHundredLeCard 26
  have hx : 400 * cardBound ^ 4 ≤ sc.T := by
    rw [hTEqPow]
    have h4 : 0 ≤ cardBound ^ 4 := by positivity
    have hFourHundredLe : (400 : ℝ) ≤ cardBound ^ 26 := le_trans (by norm_num) hHundredPowLe
    calc 400 * cardBound ^ 4 ≤ cardBound ^ 26 * cardBound ^ 4 := mul_le_mul_of_nonneg_right hFourHundredLe h4
      _ = cardBound ^ 30 := by ring
  have h23 : cardBound ^ 2 ≤ cardBound ^ 3 := pow_le_pow_right₀ hOneLeCard (by norm_num)
  have hCubeLeFourth : cardBound ^ 3 ≤ cardBound ^ 4 := pow_le_pow_right₀ hOneLeCard (by norm_num)
  have hZpowNegEq : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have hInvMulLe : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have hInvMulEq : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos.ne',
        mul_one]
    rw [hInvMulEq]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = filtrationData.coord3 := hScale
  have htop : filtrationData.top (w.A.res p.1.P) = partitionValue (w.A.res p.1.P) (fun o α => W α o) := by
    rw [SignedDigitExpansion.top, partitionValue, hk]
  have hH : norm2 (partitionValue (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := normFromZero_partitionElement_sq hScale.compare_of_coordinate_dependence
  have hcard : Real.log (Fintype.card (κ → ResidueVector w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; exact hOneLeT)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
    exact sc.tLe.trans (pow_le_one₀ (div_nonneg he0.le hTPos.le) hq)
  have hCardLogLe : (Fintype.card w.D : ℝ) * Real.log ω ≤ cardBound ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with hEmpty | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.contextCondition.2 (pos α)).2.2
      have hOneLeOmega : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact hCardPos.le
      · have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have hAlgNonneg : (0 : ℝ) ≤ AlgNumbers (pos α) := Nat.cast_nonneg _
        have hOmegaLeAlg : (ω : ℝ) ≤ AlgNumbers (pos α) := by
          have hMulOmega := mul_le_mul_of_nonneg_right hOneLeCardD (show (0 : ℝ) ≤ ω by linarith)
          have hMulTau := mul_le_mul_of_nonneg_right hτ1 hAlgNonneg
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (AlgNumbers (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hOmegaLeAlg) (Nat.cast_nonneg _)
          _ ≤ cardBound := hQ
  have hNormTopSq : norm2 (filtrationData.top (w.A.res p.1.P)) ^ 2 ≤ cardBound ^ 2 := by
    rw [htop, hH]
    refine (ZeroEstimates.entropy_le_log_card hScale.compare_of_coordinate_dependence).trans ?_
    rw [hcard]
    rcases hCardLogLe with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ cardBound * cardBound :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hCardPos.le
        _ = cardBound ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have hNormAux := normOf_nonneg (filtrationData.top (w.A.res p.1.P))
  have hTop : norm2 (filtrationData.top (w.A.res p.1.P)) ≤ cardBound := by nlinarith
  have hA2 := MixtureNormBound.reducedResidueMixture_norm_sq_le w p X hG.hNondegenerate pos hG.inj t ht
  have hR := MixtureNormBound.log_card_residue_le_bound K
  have hNormSq : norm2 (reducedResidueMixture w p X pos t) ^ 2 ≤ cardBound ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ cardBound * cardBound :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) hCardPos.le
      _ = cardBound ^ 2 := by ring
  have hm0 := normOf_nonneg (reducedResidueMixture w p X pos t)
  have hA : norm2 (reducedResidueMixture w p X pos t) ≤ cardBound := by nlinarith
  have hf : entropyScale (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    errorBound_le_two_e_div_T hHundredLeT he0 sc.power_bound (by linarith [sc.eps_pos]) (by linarith [sc.tLe, sc.eps_pos])
  have hf' : entropyScale (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) hOneLeT)
  have hSqrtNonneg : 0 ≤ entropyScale (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [hZpowNegEq]
    calc 100 * sc.e * (3 * cardBound ^ 3 + cardBound ^ 2) ≤ sc.e * (400 * cardBound ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := hInvMulLe
  · rw [hZpowNegEq]
    have a1 : (Fintype.card κ : ℝ) * (2 * entropyScale (sc.τ / 4) sc.T) ≤ cardBound * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) hCardPos.le
    calc (Fintype.card κ : ℝ) * (2 * entropyScale (sc.τ / 4) sc.T) * (2 * cardBound ^ 3 + cardBound ^ 2)
        ≤ cardBound * (4 * sc.e) * (3 * cardBound ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg hCardPos.le (by linarith))
      _ ≤ sc.e * (400 * cardBound ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := hInvMulLe

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
