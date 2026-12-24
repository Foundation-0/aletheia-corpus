/- Reading edition
For a multiplier of small house, finds a uniform bound on conjugated digit lifts whose
ratio with the moduli is at most 4/T⁴⁰ after scaling by degree.
-/

module

public import P.AuxiliaryBounds.D.DigitRealizationNormBounds
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.BoundedNumerators
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem exists_numerator_bound (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) {π : 𝓞 L}
    (hHousePiLeT : NumberField.house (π : L) ≤ sc.T) (hW : w.supportedSet ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : ResidueVector w.D (ST.D α * ST.h ^ 2), maxCoordAbs (w.galoisConjugateBasis component2) (π * lift2 (w.galoisConjugateBasis component2) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.hU2 α + (ST.hU2 α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.hU2 α : ℝ) with hUDef2
  set qq : ℝ := (q α : ℝ) with hqqDef
  set c : ℝ := w.supportedSet with hc
  set X : ℝ := c * T * c * d * Q with hX
  have hHundredLeC : 100 ≤ c := w.reduction8.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.reduction8.filtrationScore_le_genericInner
  have hdNonneg : 0 ≤ d := Nat.cast_nonneg _
  have hcLeCTenth : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have hcFourthLeCTenth : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have hcLeT : c ≤ T := hcLeCTenth.trans hW
  have hOneLeT : 1 ≤ T := hc1.trans hcLeT
  have hTPos : 0 < T := by linarith
  have hOneLeQ : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hUNonneg : 0 ≤ U := Nat.cast_nonneg _
  have hqqPos : 0 < qq := by rw [hqqDef]; exact_mod_cast NeZero.pos (q α)
  have hTFortiethPos : 0 < T ^ 40 := pow_pos hTPos 40
  have hFourTPowQLeU : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.hSizeLe11 α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 hUNonneg)
    have h2 := mul_le_mul_of_nonneg_right h1 hTFortiethPos.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have hUTPowLeQQ : U * T ^ 41 ≤ qq := ST.hFloorMul α
  have hXNonneg : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have hShiftedStepBound := w.house_integerLift_le component2 x
    have hHousePiLiftLe : NumberField.house (((π * lift2 (w.galoisConjugateBasis component2) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * lift2 (w.galoisConjugateBasis component2) x : 𝓞 L)) : L) = (π : L) * ((lift2 (w.galoisConjugateBasis component2) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul hHousePiLeT hShiftedStepBound (NumberField.house_nonneg _) hTPos.le
    unfold maxCoordAbs
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.reduction8.house component2 (π * lift2 (w.galoisConjugateBasis component2) x)).1 j
    have hle : ((((w.galoisConjugateBasis component2).repr (π * lift2 (w.galoisConjugateBasis component2) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.galoisConjugateBasis component2).repr (π * lift2 (w.galoisConjugateBasis component2) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * lift2 (w.galoisConjugateBasis component2) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left hHousePiLiftLe hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hXNonneg).le
    have hUPos : 0 < U := by nlinarith [pow_pos hTPos 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have hXLeCCubeTQ : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have hTQNonneg : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) hTQNonneg
      have hcFourthLeT : c ^ 4 ≤ T := hcFourthLeCTenth.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this hTFortiethPos.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXLeCCubeTQ (by positivity)) hTFortiethPos.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have hTwoCFourthTPowQLe : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have hTPowSuccLe : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ hOneLeT (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right hcFourthLeT (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right hTPowSuccLe (by positivity : (0:ℝ) ≤ Q)]
      have hTwoCTPowLe : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have hTPowAddTwoLe : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ hOneLeT (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) hOneLeQ
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans hcLeT) hUNonneg) hTFortiethPos.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ hUPos, ← div_eq_inv_mul, le_div_iff₀ hTFortiethPos]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ hqqPos, ← div_eq_inv_mul, le_div_iff₀ hTFortiethPos]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr hTFortiethPos.le
    rw [mul_add]
    linarith

end ZeroEstimates.Field.Quantitative2.BoundedNumerators
