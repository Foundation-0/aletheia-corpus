/- Reading edition
Proves the stated bound on entries of an integer matrix conjugate to a symmetric operator
commuting with a reduced positive form, in terms of the trace of its square.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.A.AckermannReductionBounds
import P.Siegel.E.ExplicitTraceBoundIntegerMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open Matrix
open Siegel2 (intMatrixToReal2 LaurentPoly)

theorem conjugate_entry_bound_holds : ConjugatedMatrixEntryBound := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have hROne : 1 ≤ R := by unfold ScaleAtLeast65536 at hR; omega
  have hRPos : (0 : ℝ) < R := by exact_mod_cast hROne
  obtain ⟨C, hC, H⟩ := Siegel2.explicit_integer_entry_trace_bound κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have hTransposeInv : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (intMatrixToReal2 Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * intMatrixToReal2 Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, hTransposeInv]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have hTraceLe : (intMatrixToReal2 Z * intMatrixToReal2 Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (intMatrixToReal2 Z), nonsing_inv_mul_cancel_left _ _ u]
      exact hTraceLe) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast tower_le_ackermann (k := 5) hROne le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end PureShimuraBounds2.ValuationMatrixBounds
