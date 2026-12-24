/- Reading edition
Defines row factors that scale only the true member of each pair and proves that
multiplying matrix rows by units preserves the frame property.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ScaledShearNondegeneracyAndTranslation

variable {ι : Type} {dep : ι → ℕ}

def pairedRowScale {R : Type} [One R] (u : ι → R) : IsPlaneNorm dep → R
  | (_, false) => 1
  | (β, true) => u (G.SignedDigitExpansion.slot β)

theorem is_unit_paired_row_scale {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : IsPlaneNorm dep) :
    IsUnit (pairedRowScale u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem isFrame_row_scale {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (ResidueClosureWittVectors p))
    (c : σ → ResidueClosureWittVectors p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame2 w) :
    IsFrame2 (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame2
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end ScaledShearNondegeneracyAndTranslation

open ScaledShearNondegeneracyAndTranslation in
theorem scaled_shear_nondegenerate_and_translate : pairedProcessReduction := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => pairedRowScale u α * P.2 (K.indexedBlockRow (IsPlaneNorm dep) α l),
    isFrame_row_scale _ _ (is_unit_paired_row_scale hu) (((hR K).1 (IsPlaneNorm dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.survives dep y fun α l => pairedRowScale u α * P.2 (K.indexedBlockRow
      (IsPlaneNorm dep) α l)) =
      Matrix.of fun α l => pairedRowScale u α * P.2 (shearedCoordinateRows K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.survives, shearedCoordinateRows, pairedRowScale, ← hy]
      ring
    · rfl
  simp only [stageSubmodule2, exponent_arith_bound, IntervalDimensionModel.point2, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).spanningFamily.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (is_unit_paired_row_scale hu))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
