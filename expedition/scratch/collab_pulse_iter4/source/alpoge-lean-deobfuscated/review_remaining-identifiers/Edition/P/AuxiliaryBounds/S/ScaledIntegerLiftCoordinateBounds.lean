/- Reading edition
Combines scale and house assumptions to bound dimension ratios, logarithmic cardinalities
of modular coordinate spaces, and coordinates of integer lifts multiplied by a fixed
algebraic integer.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldFactorizationScales
public import P.AuxiliaryBounds.B.BoxEstimatesForConjugateBases

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep}
  {p : Place2 L} {s : σ → ℝ} {cS : ℕ}

theorem dimension_card_and_lift_bounds (ST : FactorizationScaleData w sc g component2 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (hHousePiLeT : NumberField.house (π : L) ≤ sc.T) (hW : w.supportedSet ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (ResidueVector w.D (ST.h * ST.D α))) ≤ ST.scale10.T) ∧
      ∀ α (x : ResidueVector w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * maxCoordAbs (w.galoisConjugateBasis component2) (-(π * lift2 (w.galoisConjugateBasis component2) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hT40Pos : 0 < sc.T ^ 40 := pow_pos hTPos 40
  have hInvT40Nonneg : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr hT40Pos.le
  have hInvMulPow : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ hT40Pos.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.hTPowLe15
  have hHPos : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos hTPos 41) hh
  have hb : IntegralBasisBounds2 (w.galoisConjugateBasis component2) w.supportedSet := w.reduction8.conjugate_basis_bound component2
  have hc1 : 1 ≤ w.supportedSet := hb.one_le
  have hc0 : 0 ≤ w.supportedSet := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := hb.card_le
  have hPow4LeT : w.supportedSet ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have hLeT : w.supportedSet ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) hPow4LeT
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc hLeT
  have hCardRatio : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hHPos]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := hInvMulPow.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh hInvT40Nonneg
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ hOneLeT
  have hOneLeT41 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ hOneLeT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hT40Ge16 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ hOneLeT (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT40Ge16
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (ResidueVector w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [ResidueVector, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.hFieldsEq.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) hOneLeT41 zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.hScaledDLeQ2 α
    have hLogLe : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left hLogLe (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : maxCoordAbs (w.galoisConjugateBasis component2) (-(π * lift2 (w.galoisConjugateBasis component2) x)) = maxCoordAbs (w.galoisConjugateBasis component2) (π * lift2 (w.galoisConjugateBasis component2) x) := by
      simp only [maxCoordAbs, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.maxCoordAbs_mul_le π (lift2 (w.galoisConjugateBasis component2) x)
    have hiv : (maxCoordAbs (w.galoisConjugateBasis component2) (lift2 (w.galoisConjugateBasis component2) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (maxCoordAbs_integerLift_lt (w.galoisConjugateBasis component2) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.supportedSet ^ 3 := pow_nonneg hc0 3
    have hProdNonneg : 0 ≤ w.supportedSet ^ 3 * sc.T := mul_nonneg hc3 hTPos.le
    have hA : w.supportedSet ^ 3 * NumberField.house (π : L) * (maxCoordAbs (w.galoisConjugateBasis component2) (lift2 (w.galoisConjugateBasis component2) x) : ℝ) ≤
        w.supportedSet ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hHousePiLeT hc3) hiv (Nat.cast_nonneg _) hProdNonneg
    have hTLeCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ hOneLeT (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (maxCoordAbs (w.galoisConjugateBasis component2) (π * lift2 (w.galoisConjugateBasis component2) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.supportedSet ^ 3 * NumberField.house (π : L) *
            (maxCoordAbs (w.galoisConjugateBasis component2) (lift2 (w.galoisConjugateBasis component2) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.supportedSet ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.supportedSet * (w.supportedSet ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg hProdNonneg hX)
      _ = w.supportedSet ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow4LeT hTPos.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, hInvMulPow]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.hScaledDLeQ2 α) (by positivity)

end ZeroEstimates.Field.Quantitative2
