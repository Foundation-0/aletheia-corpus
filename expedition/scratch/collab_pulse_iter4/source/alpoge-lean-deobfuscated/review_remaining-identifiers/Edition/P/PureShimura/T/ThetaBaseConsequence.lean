/- Reading edition
Derives a uniform statement from the theta base existence hypothesis by instantiating it
at parameter one and extracting the resulting level data.
-/

import P.PureShimura.T.ThetaNonvanishingAndRationalCasts
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.E.ExplicitTowerBoundTransfer
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints hiding hMem8 realSquareMatrix matrixCentralizer
open W (IsBoundedAlgebraic HasBoundedRepresentative)
open W.CramerKernelSpan
variable {g : ℕ} {τ : CoordinateFamily g} {s : ℂ} {B : ℝ}
theorem theta_base_consequence (base : PureShimuraBounds2.WeightedTensor.ThetaBaseExistence) : nearIntegerCongruenceMembership := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  have pm := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect (PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer.card_perm_layered_index_le_factorial g M)
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M)), by have := Fintype.card_pos (α := Equiv.Perm (LayeredIndex g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, hPiSpec, -, hMono⟩ := b.mono δ
    obtain ⟨t, t2, hT⟩ := hMono _ hτ
    obtain ⟨i, hi⟩ := exists_theta_ne_zero3 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * thetaConstantAtLevel M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * thetaConstantAtLevel M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (hT ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, hPiSpec, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (LayeredIndex g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, hKappa, v⟩ := (compatibleLift_of_integral_action complex_structure_properties gram_bounds δ hτ (ratIndicator_invariant_of_level_two complex_structure_properties (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero hKappa, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := IsKeyConsistent.exists_shift_of_congruent_one h (IsKeyConsistent.cI2 c)
    have := v M _ (by positivity) dvd_rfl (IsKeyConsistent.cI2 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      IsKeyConsistent.thetaValue_shift_by_level _ _ _ hM, ← IsKeyConsistent.thetaNull_eq_rational, ← IsKeyConsistent.thetaNull_eq_rational, uniformHeightOrSubspace.toFamily2, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), ex_intCast, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ hKappa]
end PureShimura2.SubdataAndModularForms.T
