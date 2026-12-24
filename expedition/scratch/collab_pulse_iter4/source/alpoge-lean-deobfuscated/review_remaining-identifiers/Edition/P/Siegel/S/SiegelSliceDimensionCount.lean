/- Reading edition
Studies the complex slice of symmetric matrices whose period tangent lies in the
complexified Lie algebra, relating it to an anticommuting real slice and showing the real
dimension is twice the complex dimension.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.C.ComplexStructureMatrixIdentities

noncomputable section
namespace Siegel2.SliceDimension
open Matrix Complex Siegel2.ComplexStructureMatrixIdentities
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem isInfinitesimallySymplectic_of_mem_span {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔩) : IsInfinitesimallySymplectic Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hJMap : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    have h0 : (Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A).map (Rat.castHom ℝ) = 0 := by
      rw [h A hA]; simp
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h0
    unfold IsInfinitesimallySymplectic
    simpa [hJMap, toR] using h0
  | zero => simp [IsInfinitesimallySymplectic]
  | add x y _ _ hx hy =>
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_add, add_mul, mul_add]
    calc xᵀ * J (Fin g) ℝ + yᵀ * J (Fin g) ℝ + (J (Fin g) ℝ * x + J (Fin g) ℝ * y)
        = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsInfinitesimallySymplectic at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

theorem complexStructure_commutator_mem {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔩) :
    hcLe2 τ * Y - Y * hcLe2 τ ∈ project2 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have : hcLe2 τ * (x + y) - (x + y) * hcLe2 τ = (hcLe2 τ * x - x * hcLe2 τ) + (hcLe2 τ * y - y * hcLe2 τ) := by
      rw [mul_add, add_mul]; abel
    rw [this]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ c hx

theorem toC_smul (c : ℝ) (A : MatrixFamily g ℝ) : toC (c • A) = (c : ℂ) • toC A := by
  ext i j; simp [toC]

theorem map_conj_toC_mul (A : MatrixFamily g ℝ) (M : MatrixFamily g ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, toC_conj]

theorem map_conj_mul_toC (A : MatrixFamily g ℝ) (M : MatrixFamily g ℂ) :
    (M * toC A).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * toC A := by
  rw [Matrix.map_mul, toC_conj]

theorem map_conj_smul (c : ℂ) (M : MatrixFamily g ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem realSliceMatrix_mem_anticommuting {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (s : CoordinateFamily g) : realSliceMatrix τ s ∈ anticommutingSubmodule τ := by
  have e1 := J_mul_residue h s
  have e2 := residue_mul_J h s
  have e3 := congrArg (fun M : MatrixFamily g ℂ => M.map (starRingEnd ℂ)) e1
  have hConj := congrArg (fun M : MatrixFamily g ℂ => M.map (starRingEnd ℂ)) e2
  simp only [map_conj_toC_mul, map_conj_mul_toC, map_conj_smul, map_neg, conj_I, neg_neg] at e3 hConj
  simp only [anticommutingSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply toC_injective2
  rw [toC_add2, to_complex_mul, to_complex_mul, toC_realSlice_eq_add_conj, mul_add, add_mul, e1, e3, e2, hConj]
  have : (toC (0 : MatrixFamily g ℝ)) = 0 := by ext i j; simp [toC]
  rw [this]
  module

theorem residueSum_eq_real_add_imag {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (s : CoordinateFamily g) :
    residue_partition_sum_mem τ s = toC ((1 / 2 : ℝ) • realSliceMatrix τ s) + I • toC ((1 / 2 : ℝ) • (hcLe2 τ * realSliceMatrix τ s)) := by
  have e1 := J_mul_residue h s
  have e3 := congrArg (fun M : MatrixFamily g ℂ => M.map (starRingEnd ℂ)) e1
  simp only [map_conj_toC_mul, map_conj_smul, map_neg, conj_I, neg_neg] at e3
  rw [toC_smul, toC_smul, to_complex_mul, toC_realSlice_eq_add_conj, mul_add, e1, e3]
  push_cast
  match_scalars <;> ring_nf <;> simp only [I_sq] <;> ring


theorem complexStructure_mul_mem_of_anticommuting {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔩)
    (hA : Y ∈ anticommutingSubmodule τ) : hcLe2 τ * Y ∈ project2 𝔩 := by
  have hz : hcLe2 τ * Y + Y * hcLe2 τ = 0 := by
    simpa [anticommutingSubmodule, LinearMap.mem_ker] using hA
  have e : hcLe2 τ * Y = (1 / 2 : ℝ) • (hcLe2 τ * Y - Y * hcLe2 τ) := by
    rw [eq_neg_of_add_eq_zero_right hz]; module
  rw [e]; exact Submodule.smul_mem _ _ (complexStructure_commutator_mem h hY)

theorem tangent_mem_complexSpan_iff_real {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ) (s : CoordinateFamily g) :
    residue_partition_sum_mem τ s ∈ degreeBlock 𝔩 ↔ realSliceMatrix τ s ∈ project2 𝔩 := by
  rw [residueSum_eq_real_add_imag h.1 s, ((estimates3 g).2.2 𝔩).1]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := Submodule.smul_mem (project2 𝔩) (2 : ℝ) h1
    rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
  · intro hY
    exact ⟨Submodule.smul_mem _ _ hY,
      Submodule.smul_mem _ _ (complexStructure_mul_mem_of_anticommuting h hY (realSliceMatrix_mem_anticommuting h.1 s))⟩

def symmSlice (𝔩 : Lie g) (τ : CoordinateFamily g) : Submodule ℂ (CoordinateFamily g) where
  carrier := {s | s.IsSymm ∧ residue_partition_sum_mem τ s ∈ degreeBlock 𝔩}
  add_mem' := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.add ht, by rw [residue_add7]; exact add_mem hs' ht'⟩
  zero_mem' := ⟨isSymm_zero, by simp [residue_partition_sum_mem]⟩
  smul_mem' := by
    rintro c s ⟨hs, hs'⟩
    exact ⟨hs.smul c, by rw [residue_smul]; exact Submodule.smul_mem _ c hs'⟩

theorem slice_eq_span (𝔩 : Lie g) (τ : CoordinateFamily g) : slice 𝔩 τ = symmSlice 𝔩 τ :=
  Submodule.span_eq (symmSlice 𝔩 τ)

theorem real_smul_right (τ s : CoordinateFamily g) (c : ℝ) : realSliceMatrix τ ((c : ℂ) • s) = c • realSliceMatrix τ s := by
  unfold realSliceMatrix
  rw [residue_smul]
  ext i j
  simp
  ring

theorem realSliceMatrix_add (τ s t : CoordinateFamily g) : realSliceMatrix τ (s + t) = realSliceMatrix τ s + realSliceMatrix τ t := by
  ext i j
  simp [realSliceMatrix, residue_add7]
  ring

theorem realSliceMatrix_injective {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {s t : CoordinateFamily g} (hst : realSliceMatrix τ s = realSliceMatrix τ t) :
    s = t := by
  have e := period_mul_toC_mul τ s
  rw [hst, period_mul_toC_mul τ t] at e
  have hy : IsUnit ((τ.map im).map ofReal) := by
    exact h.2.isUnit.map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin g) (Fin g) ℝ →+* Matrix (Fin g) (Fin g) ℂ)
  have e2 := smul_right_injective (CoordinateFamily g) (by norm_num : (4 : ℂ) ≠ 0) e
  exact (hy.mul_left_cancel (hy.mul_right_cancel e2)).symm

theorem finrank_real_eq_two_mul_slice {𝔩 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔩 τ)
    (hex : ∀ Y ∈ anticommutingSubmodule τ, IsInfinitesimallySymplectic Y → ∃ s : CoordinateFamily g, s.IsSymm ∧ realSliceMatrix τ s = Y) :
    Module.finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ) = 2 * Module.finrank ℂ ↥(symmSlice 𝔩 τ) := by
  rw [← finrank_real_of_complex]
  let f : ↥(symmSlice 𝔩 τ) →ₗ[ℝ] ↥(project2 𝔩 ⊓ anticommutingSubmodule τ) :=
    { toFun := fun s => ⟨realSliceMatrix τ s.1, (tangent_mem_complexSpan_iff_real h s.1).1 s.2.2, realSliceMatrix_mem_anticommuting h.1 s.1⟩
      map_add' := fun s t => Subtype.ext (realSliceMatrix_add τ s.1 t.1)
      map_smul' := fun c s => Subtype.ext (real_smul_right τ s.1 c) }
  have hf : Function.Bijective f := by
    refine ⟨fun s t hst => Subtype.ext (realSliceMatrix_injective h.1 (congrArg Subtype.val hst)), ?_⟩
    rintro ⟨Y, hYSub, hYProp⟩
    obtain ⟨s, hs, rfl⟩ := hex Y hYProp (isInfinitesimallySymplectic_of_mem_span h.2.1 hYSub)
    exact ⟨⟨s, hs, (tangent_mem_complexSpan_iff_real h s).2 hYSub⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

theorem slice_characterization_and_dimension {τ₀ : CoordinateFamily g} (𝔩 : Lie g) (h : TorsionMatrixCompatibility 𝔩 τ₀)
    (hex : ∀ Y ∈ anticommutingSubmodule τ₀, IsInfinitesimallySymplectic Y → ∃ s : CoordinateFamily g, s.IsSymm ∧ realSliceMatrix τ₀ s = Y) :
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ realSliceMatrix τ₀ s ∈ project2 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ residue_partition_sum_mem τ₀ s ∈ degreeBlock 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = hFinMod 𝔩 τ₀ ∧
      Module.finrank ℝ ↥(project2 𝔩 ⊓ anticommutingSubmodule τ₀) = 2 * hFinMod 𝔩 τ₀ := by
  have hr := finrank_real_eq_two_mul_slice h hex
  refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
  · rw [slice_eq_span]; exact and_congr_right fun _ => tangent_mem_complexSpan_iff_real h s
  · rw [slice_eq_span]; exact Iff.rfl
  · rw [slice_eq_span]; unfold hFinMod; omega
  · unfold hFinMod; omega

end Siegel2.SliceDimension
