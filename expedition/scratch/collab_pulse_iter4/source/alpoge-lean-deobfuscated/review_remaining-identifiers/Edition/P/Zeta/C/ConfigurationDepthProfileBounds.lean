/- Reading edition
Builds the depth functions and digit families attached to a configuration, then verifies
size, scale, nondegeneracy, pointwise profile comparisons, layout bounds and approximation
stability for all sufficiently large parameters.
-/

module

public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.C.CopyFrameProfileOrder
public import P.Zeta.C.CopyFrameUniformSizeParameters
public import P.Zeta.C.CopyFrameJointNondegeneracy
public import P.Zeta.C.CopyFrameSeparatedSchemeBounds
public import P.Zeta.W.WeightedCopyFrameFlatness

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CopyFrame

variable {E : ZeroDensityData2 L} (F : E.CopyFrame)

open Classical in
def fixedSlotDepths : DepthProfile L := fun τ' j => if j < E.index7 ∧ E.frobeniusNormalize (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def pairDepths : DepthProfile L := singleDepth F.τ F.i F.f + singleDepth F.V.1 F.V.2 F.r

theorem s_eq_base_factor_mul_q0 : F.s = E.weightLevelSet F.pairDepths := rfl

def modulusOf (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance modulusOf_neZero (i : Option (Fin F.M)) : NeZero (F.modulusOf i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def digitsOf : ∀ i : Option (Fin F.M), SampleDomain → ResidueVector E.w.D (F.modulusOf i)
  | none => F.X
  | some k => F.coords3 k

end CopyFrame

theorem exists_const_size_conditions : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (∀ a ∈ [F.y, F.s, F.exceptionRateNNReal, F.fixedSiteWeight, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.SizeParams F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.AdmissibleModulus F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  CopyFrameEstimates.UniformSizeParameters.uniform_copy_frame_size_params

theorem on_smul_of_le_one {E : ZeroDensityData2 L} {m : ℕ} {a : GaloisWeightFamily L} (h : GaloisWeightFamily.On2 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    GaloisWeightFamily.On2 E.g m (t • a) :=
  CopyFrameEstimates.UniformSizeParameters.profile_on_smul_of_le_one h ht

theorem nondegenerate_digit_families {E : ZeroDensityData2 L} (F : E.CopyFrame) :
    Uniform2 F.X ∧ E.jointlyNondegenerate F.coords3 ∧ (∀ k, Uniform2 (E.addLiftedResidues F.X (F.coords3 k))) ∧ E.jointlyNondegenerate F.digitsOf :=
  CopyFrameEstimates.CopyFrameInputFamily.copy_frame_nondegeneracy F

theorem profile_pointwise_bounds {E : ZeroDensityData2 L} (F : E.CopyFrame) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.exceptionRateNNReal τ j μ ≤ F.s τ j μ) ∧ F.fixedSiteWeight = F.exceptionRateNNReal + F.c :=
  CopyFrameEstimates.ProfileOrder.order F

theorem depth_and_layout_bounds : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (∀ τ j μ, F.c τ j μ ≤ E.weightLevelSet F.fixedSlotDepths τ j μ) ∧ E.disjointSupports F.pairDepths F.fixedSlotDepths ∧
      (∀ V, E.classMass F.pairDepths V ≤ 2 * F.r) ∧ (∀ V, E.classMass F.fixedSlotDepths V ≤ 2 * F.r) ∧
      ((E.total_layout_size_le F.pairDepths + E.total_layout_size_le F.fixedSlotDepths : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.pairDepths τ j ≤ F.m) ∧
      ∀ τ j, F.fixedSlotDepths τ j ≤ F.m :=
  CopyFrameEstimates.SeparatedSchemeStability.pair_and_fixed_slot_depth_bounds

theorem column_norm_eq_base : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, ∀ j, norm2 (F.gatheredCopy j) = F.evalNorm :=
  CopyFrameEstimates.CopyFrameInputFamily.copy_term_norm_eq

theorem combination_flat_and_norm_le : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.IsFlatAt (F.weightedCopySum w) ∧ (F.weightedCopySum w).mean2 = 0 ∧ norm2 (F.weightedCopySum w) ≤ E.Z ^ (κ + 1) :=
  CopyFrameEstimates.WeightedCopyFlatness.weighted_copy_flat_moment_and_norm_bounds

theorem approximation_stable_for_profiles (hH : Quantitative2.BandApproximantExists L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    E.liftStable F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.liftStable F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  CopyFrameEstimates.SeparatedSchemeStability.joinAt hH

end ZetaTheory.ZeroDensityData2

end
