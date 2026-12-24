/- Reading edition
Proves multiplication and power rules for weighted control conditions and uses inverse
height control to construct nonzero sections and common denominators.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
set_option autoImplicit false

namespace UniformPoints2.GradedSectionGrowth.C
open UniformBounds2 Set DerivationHeights.Frame2.J
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K}
  {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K}

theorem control_mul_of_valuation_le (h : AdaptedHeightBound D μ m w g) {a : K} (l : ∀ O, IsDiscreteValuationRingOver k O → O.valuation a * w O ≤ w' O) : AdaptedHeightBound D μ m w' (a * g) :=
  fun O o π u => mul_assoc a g _ ▸ (h O o π u).smul (l O o)

theorem hStepAux5 : AdaptedHeightBound D μ 0 (fun _ => 1) 1 := fun O _ π _ => heightConductorBound_zero_iff.2 (by simp)

theorem low {y : ι → K} (h : ∀ a ∈ insert 1 (range y), AdaptedHeightBound D μ m (fun _ => 1) (g * a)) :
    AdaptedHeightBound D μ m (fun O => (ht y O)⁻¹) g := fun O o π u => by
  obtain ⟨β, a, b, c⟩ := exists_mem_valuation_eq_height y O
  have := (h β a O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [mul_one, map_inv₀, c])
  rwa [mul_right_comm, mul_comm β⁻¹, mul_inv_cancel_right₀ b] at this

variable [CharZero k] (control_assignment_properties_proof : ControlAssignmentProperties) (f : TranscendenceBasisWithDualDerivations z D)
include control_assignment_properties_proof f

theorem control_mul {m' : ℕ} {g' : K} (h : AdaptedHeightBound D μ m w g) (h' : AdaptedHeightBound D μ m' w' g') : AdaptedHeightBound D μ (m + m') (fun O => w O * w' O) (g * g') :=
  ((control_assignment_properties_proof k K f.fg σ z D f μ m w).2.2 g h).1 m' w' g' h'

theorem control_pow (h : AdaptedHeightBound D μ m w g) (n : ℕ) : AdaptedHeightBound D μ (m * n) (fun O => w O ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using hStepAux5
  | succ n ih => simpa only [← pow_succ, ← Nat.mul_succ] using control_mul control_assignment_properties_proof f ih h

theorem exists_nonzero_control_one_of_inv_ht (hDualDerivations : DualDerivationsAndJacobianChange) (hJacobian7 : localJacobianBoundProperties) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0)
    (h : AdaptedHeightBound D μ m (fun O => (ht y O)⁻¹) g) : ∃ c ≠ 0, AdaptedHeightBound D μ (m * (2 * Fintype.card σ) + 1) (fun _ => 1) c := by
  obtain ⟨⟨D', f', -⟩, r⟩ := hDualDerivations k K f.fg σ y tb
  have := control_mul control_assignment_properties_proof f (control_pow control_assignment_properties_proof f h (2 * Fintype.card σ)) ((control_assignment_properties_proof k K f.fg σ z D f μ 1 fun O => ht y O ^ (2 * Fintype.card σ)).2.1
    (map_log_jacobian_det D y) fun O o => ((hJacobian7 k K f.fg σ y D' f' O o).1).imp fun u p => ⟨p.1, by
      rw [(r z D f).2 D' f' u, pow_one, map_mul, mul_left_comm]
      exact le_mul_of_one_le_right' (by simpa using p.2)⟩)
  exact ⟨_, mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ n) (r z D f).1), control_mul_of_valuation_le this fun O _ => by
    rw [map_one, one_mul, ← mul_pow, inv_mul_cancel₀ (height_pos y O).ne', one_pow]⟩

theorem den (level2 : uniformGeneralTypeBound) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0) (h : AdaptedHeightBound D μ m (fun O => (ht y O)⁻¹) g)
    (x : ι → K) : ∃ d ≠ 0, ∃ L, ∀ a ∈ insert 1 (range x), AdaptedHeightBound D μ (m * L) (fun _ => 1) (d * a) := by
  obtain ⟨d, d0, L, hL⟩ := level2 k K σ ι y x fun i => tb.isAlgebraic_field.isAlgebraic _
  refine ⟨d * g ^ L, mul_ne_zero d0 (pow_ne_zero _ n), L, fun a m => mul_right_comm d a _ ▸ control_mul_of_valuation_le (control_pow control_assignment_properties_proof f h L) fun O o => ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos y O) L), one_mul, map_mul]
  refine le_trans (mul_le_mul' le_rfl ?_) (hL O o.2)
  obtain rfl | ⟨i, rfl⟩ := m
  exacts [(map_one _).trans_le (one_le_height7 x O), valuation_le_inv_height x O i]

end UniformPoints2.GradedSectionGrowth.C
