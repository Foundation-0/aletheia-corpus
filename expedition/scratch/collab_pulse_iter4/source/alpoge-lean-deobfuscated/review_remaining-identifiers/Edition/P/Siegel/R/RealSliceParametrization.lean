/- Reading edition
Computes transposes of the period inclusion and quotient matrices and proves that
symmetric matrices parametrize, uniquely, the infinitesimally symplectic real matrices
anticommuting with the complex structure.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.C.ComplexStructureMatrixIdentities

noncomputable section
namespace Siegel2.RealSliceParametrization
open Matrix Complex Siegel2.ComplexStructureMatrixIdentities
variable {g : ℕ}

theorem inclusion_transpose_eq {σ : CoordinateFamily g} (hσ : σ.IsSymm) : (periodGraphInclusion σ)ᵀ = -(periodGraphQuotient σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [periodGraphInclusion, periodGraphQuotient, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem quotient_transpose_eq {σ : CoordinateFamily g} (hσ : σ.IsSymm) : (periodGraphQuotient σ)ᵀ = -(J (Fin g) ℂ * periodGraphInclusion σ) := by
  ext i j
  rcases i with i | i <;>
    simp [periodGraphInclusion, periodGraphQuotient, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem inclusion_mul_quotient_symplectic {σ t : CoordinateFamily g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (periodGraphInclusion σ * t * periodGraphQuotient σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (periodGraphInclusion σ * t * periodGraphQuotient σ) = 0 := by
  rw [transpose_mul, transpose_mul, inclusion_transpose_eq hσ, quotient_transpose_eq hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem map_conj_smul {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem realSlice_isInfSymplectic {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) {s : CoordinateFamily g} (hs : s.IsSymm) : IsInfinitesimallySymplectic (realSliceMatrix τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (conjugateTauMatrix τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (realSliceMatrix τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * realSliceMatrix τ₀ s = 0
  apply toC_injective2
  have e1 := inclusion_mul_quotient_symplectic hb hs
  have e2 := inclusion_mul_quotient_symplectic hτ hs'
  rw [← residue_conj_eq] at e2
  have hz : toC (0 : MatrixFamily g ℝ) = 0 := by ext i j; simp [toC]
  rw [toC_add2, to_complex_mul, to_complex_mul, toC_transpose2, toC_J, toC_realSlice_eq_add_conj, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have hSymplectic : (residue_partition_sum_mem τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * residue_partition_sum_mem τ₀ s = 0 := e1
  calc _ = ((residue_partition_sum_mem τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * residue_partition_sum_mem τ₀ s) +
        (((residue_partition_sum_mem τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (residue_partition_sum_mem τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [hSymplectic, e2, add_zero]

theorem realSliceMatrix_mem_anticommuting {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) (s : CoordinateFamily g) : realSliceMatrix τ₀ s ∈ anticommutingSubmodule τ₀ := by
  rw [anticommutingSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply toC_injective2
  have hz : toC (0 : MatrixFamily g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := J_mul_residue h s
  have c2 := residue_mul_J h s
  have hEigenI : toC (hcLe2 τ₀) * (residue_partition_sum_mem τ₀ s).map (starRingEnd ℂ) = I • (residue_partition_sum_mem τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, toC_conj, map_conj_smul] at this
    simpa using this
  have hEigenNegI : (residue_partition_sum_mem τ₀ s).map (starRingEnd ℂ) * toC (hcLe2 τ₀) = (-I) • (residue_partition_sum_mem τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, toC_conj, map_conj_smul] at this
    simpa using this
  rw [toC_add2, to_complex_mul, to_complex_mul, toC_realSlice_eq_add_conj, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, hEigenI, hEigenNegI]
  simp only [neg_smul]
  abel

theorem period_mul_toC_mul_eq_zero {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) {Y : MatrixFamily g ℝ} (hY : Y ∈ anticommutingSubmodule τ₀) :
    periodGraphQuotient (conjugateTauMatrix τ₀) * toC Y * periodGraphInclusion τ₀ = 0 := by
  rw [anticommutingSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (hcLe2 τ₀) * toC Y = -(toC Y * toC (hcLe2 τ₀)) := by
    rw [← to_complex_mul, ← to_complex_mul, eq_neg_iff_add_eq_zero, ← toC_add2, hY]
    ext i j; simp [toC]
  have e1 : periodGraphQuotient (conjugateTauMatrix τ₀) * (toC (hcLe2 τ₀) * toC Y) * periodGraphInclusion τ₀ = I • (periodGraphQuotient (conjugateTauMatrix τ₀) * toC Y * periodGraphInclusion τ₀) := by
    rw [← Matrix.mul_assoc, quotient_frob_mul_J h]
    simp only [Matrix.smul_mul]
  have e2 : periodGraphQuotient (conjugateTauMatrix τ₀) * (toC (hcLe2 τ₀) * toC Y) * periodGraphInclusion τ₀ =
      -(I • (periodGraphQuotient (conjugateTauMatrix τ₀) * toC Y * periodGraphInclusion τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, J_mul_inclusion_eq_I_smul h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have hScaledZero : (2 * I) • (periodGraphQuotient (conjugateTauMatrix τ₀) * toC Y * periodGraphInclusion τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp hScaledZero).resolve_left (by simp [Complex.I_ne_zero])

theorem existsUnique_realSlice_preimage {τ₀ : CoordinateFamily g} (h : τ₀ ∈ siegelProof g) {Y : MatrixFamily g ℝ} (hY : Y ∈ anticommutingSubmodule τ₀)
    (hS : IsInfinitesimallySymplectic Y) : ∃! s : CoordinateFamily g, s.IsSymm ∧ realSliceMatrix τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have hDetUnit : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have hySymm : y.IsSymm := hτ.map _
  set y' : CoordinateFamily g := y.map ofReal with hy'
  set W : CoordinateFamily g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hWMulY : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ hDetUnit, Matrix.map_one _ ofReal_zero ofReal_one]
  have hYMulW : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : periodGraphInclusion τ₀ * W * periodGraphQuotient (conjugateTauMatrix τ₀) - periodGraphInclusion (conjugateTauMatrix τ₀) * W * periodGraphQuotient τ₀ = (2 * I) • 1 := split h
  have hProdZero : periodGraphQuotient (conjugateTauMatrix τ₀) * (toC Y * periodGraphInclusion τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact period_mul_toC_mul_eq_zero h hY
  have hConjugateEq : periodGraphInclusion (conjugateTauMatrix τ₀) * (W * (periodGraphQuotient τ₀ * (toC Y * periodGraphInclusion τ₀))) = -((2 * I) • (toC Y * periodGraphInclusion τ₀)) := by
    have := congrArg (· * (toC Y * periodGraphInclusion τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hProdZero, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have hYTransJ : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [toC_add2, to_complex_mul, to_complex_mul, toC_transpose2, toC_J] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have hWSymm : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, hySymm.eq]
  have hProdSymm : (periodGraphQuotient τ₀ * toC Y * periodGraphInclusion τ₀)ᵀ = periodGraphQuotient τ₀ * toC Y * periodGraphInclusion τ₀ := by
    rw [transpose_mul, transpose_mul, inclusion_transpose_eq hτ, quotient_transpose_eq hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hJSq : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, hYTransJ, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), hJSq, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (periodGraphQuotient τ₀ * toC Y * periodGraphInclusion τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, hWSymm, hProdSymm]
    simp only [Matrix.mul_assoc]
  · apply real_eq_of_mul_inclusion_eq h
    rw [toC_realSlice_eq_add_conj, residue_conj_eq, Matrix.add_mul]
    simp only [residue_partition_sum_mem, Matrix.mul_assoc, quotient_mul_inclusion_eq_zero, Matrix.mul_zero, add_zero]
    have hImagPart : periodGraphQuotient (conjugateTauMatrix τ₀) * periodGraphInclusion τ₀ = (2 * I) • y' := quotient_frob_mul_inclusion τ₀
    rw [hImagPart]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hWMulY, Matrix.mul_one, hConjugateEq,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have hScaledProd : periodGraphQuotient τ₀ * toC (realSliceMatrix τ₀ s') * periodGraphInclusion τ₀ = (4 : ℂ) • (y' * s' * y') := period_mul_toC_mul τ₀ s'
    rw [hs'] at hScaledProd
    rw [hScaledProd, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], hWMulY, hYMulW,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end Siegel2.RealSliceParametrization
