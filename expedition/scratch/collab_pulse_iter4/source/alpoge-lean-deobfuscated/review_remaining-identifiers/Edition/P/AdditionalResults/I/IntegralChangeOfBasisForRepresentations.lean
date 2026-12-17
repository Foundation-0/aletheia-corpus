/- Reading edition
Proves that casting integral changes of basis respects inverses. Conjugating
the representation then puts the polarization form in reduced coordinates.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.IntegralChangeOfBasis
open Matrix
open Siegel2 (LaurentPoly)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem cast_matrix_one (R : Type) [Ring R] : intMatrixCast4 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem cast_matrix_transpose (R : Type) [Ring R] (a : Matrix ι ι ℤ) : intMatrixCast4 R aᵀ = (intMatrixCast4 R a)ᵀ := by
  ext; simp

theorem intCast_mul_inv_eq_one (R : Type) [Ring R] (γ : GL ι ℤ) : intMatrixCast4 R γ.1 * intMatrixCast4 R γ⁻¹.1 = 1 := by
  rw [← int_matrix_cast_mul, Units.mul_inv, cast_matrix_one]

theorem cast_inv_mul_self (R : Type) [Ring R] (γ : GL ι ℤ) : intMatrixCast4 R γ⁻¹.1 * intMatrixCast4 R γ.1 = 1 := by
  rw [← int_matrix_cast_mul, Units.inv_mul, cast_matrix_one]

theorem cast_mul_inv_mul_cancel (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : intMatrixCast4 R γ.1 * (intMatrixCast4 R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, intCast_mul_inv_eq_one, Matrix.one_mul]

theorem cast_inv_transpose_mul_cancel (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (intMatrixCast4 R γ⁻¹.1)ᵀ * ((intMatrixCast4 R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, intCast_mul_inv_eq_one, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (intMatrixCast4 ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (intMatrixCast4 ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, cast_inv_mul_self, one_mulVec] using this

def conjugatedRepresentation (L : LatticeRepresentationData Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι ProfiniteIntegers where
  toFun s := intMatrixCast4 ProfiniteIntegers γ⁻¹.1 * L.ρ s * intMatrixCast4 ProfiniteIntegers γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact cast_inv_mul_self ProfiniteIntegers γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, cast_mul_inv_mul_cancel]

end TorsionPoints2.P.IntegralChangeOfBasis

open Matrix TorsionPoints2.P.IntegralChangeOfBasis in
theorem TorsionPoints2.P.reduce2 (preliminary_input_proof : TorsionPoints2.ReductionTheoryExists) : TorsionPoints2.ReducedPolarizationBasis := by
  intro Γ ι _ _ _ L χ hLattice
  obtain ⟨E, hj, ⟨hSkewSym, hpd⟩, hinv⟩ := hLattice
  obtain ⟨γ, w, hw⟩ := preliminary_input_proof ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1)ᵀ * TorsionPoints2.intMatrixCast4 ℝ (γ.1ᵀ * E * γ.1) =
      (TorsionPoints2.intMatrixCast4 ℝ γ.1)ᵀ * (L.jᵀ * TorsionPoints2.intMatrixCast4 ℝ E) * TorsionPoints2.intMatrixCast4 ℝ γ.1 := by
    rw [TorsionPoints2.int_matrix_cast_mul, TorsionPoints2.int_matrix_cast_mul, cast_matrix_transpose]
    simp only [transpose_mul, Matrix.mul_assoc, cast_inv_transpose_mul_cancel]
  refine ⟨γ, ⟨TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1, conjugatedRepresentation L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show TorsionPoints2.intMatrixCast4 ℝ γ.1 * (TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1) = L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1
    simp only [Matrix.mul_assoc, cast_mul_inv_mul_cancel]
  · show TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1 * (TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ⁻¹.1 * L.ρ s * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1) = L.ρ s * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1
    simp only [Matrix.mul_assoc, cast_mul_inv_mul_cancel]
  · show TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j = TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1 * TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, intCast_mul_inv_eq_one, Matrix.mul_one]
  · show TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ⁻¹.1 * L.ρ s = TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ⁻¹.1 * L.ρ s * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1 * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ⁻¹.1
    simp only [Matrix.mul_assoc, intCast_mul_inv_eq_one, Matrix.mul_one]
  · show TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1 * (TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, cast_mul_inv_mul_cancel]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, cast_inv_mul_self]
  · simp only [transpose_mul, transpose_transpose, hSkewSym, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1)ᵀ * TorsionPoints2.intMatrixCast4 ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ⁻¹.1 * L.ρ s * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1)ᵀ * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers (γ.1ᵀ * E * γ.1) *
        (TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ⁻¹.1 * L.ρ s * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1) = χ s • TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers (γ.1ᵀ * E * γ.1)
    rw [TorsionPoints2.int_matrix_cast_mul, TorsionPoints2.int_matrix_cast_mul, cast_matrix_transpose]
    simp only [transpose_mul, Matrix.mul_assoc, cast_inv_transpose_mul_cancel, cast_mul_inv_mul_cancel]
    rw [show (L.ρ s)ᵀ * (TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers E * (L.ρ s * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1)) =
      ((L.ρ s)ᵀ * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers E * L.ρ s) * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show Siegel2.LaurentPoly _ ((TorsionPoints2.intMatrixCast4 ℝ γ⁻¹.1 * L.j * TorsionPoints2.intMatrixCast4 ℝ γ.1)ᵀ * TorsionPoints2.intMatrixCast4 ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
