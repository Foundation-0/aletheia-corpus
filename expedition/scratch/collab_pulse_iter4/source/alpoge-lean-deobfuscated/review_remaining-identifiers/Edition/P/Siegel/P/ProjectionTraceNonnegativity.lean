/- Reading edition
Shows that for positive definite H and H-symmetric A, a trace built from a projection onto
a column space is nonnegative, and vanishes only when that column space is A-invariant.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticUniformization

private theorem trace_mul_posDef_posSemidef_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, hWitness⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have hTraceOuterMul : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have hTraceEq9 : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [hWitness, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => hTraceOuterMul i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨hTraceEq9 ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [hTraceEq9, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have hYMulVecZero : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [hWitness, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (hYMulVecZero i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have hDetXUnit : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X hDetXUnit, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem eq_zero_of_conj_posDef_eq_zero {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have hWitness : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have hQuadForm : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [hQuadForm, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (hWitness (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem projection_trace_nonneg_proof : ProjectionTraceNonneg := by
  intro p r _ _ _ _ H A B hH hA hB
  have hHSymm : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hASelfAdjoint : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := hA
    rwa [transpose_mul, hHSymm] at h
  obtain ⟨G, hGDef⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← hGDef] at h
  have hDetGUnit : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGSymm : Gᵀ = G := by rw [hGDef, transpose_mul, transpose_mul, hHSymm, transpose_transpose, Matrix.mul_assoc]
  have hInvSymm : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGSymm]
  obtain ⟨P, hPDef⟩ : ∃ P, P = projectionMatrix H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [hPDef, hGDef]; rfl
  rw [← hPDef]
  have hPIdempotent : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← hGDef, nonsing_inv_mul G hDetGUnit, Matrix.mul_one, hP]
  have hPSelfAdjoint : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, hHSymm, hInvSymm, Matrix.mul_assoc]
  obtain ⟨Q, hQDef⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← hQDef]
  have hQSelfAdjoint : Qᵀ * H = H * Q := by
    rw [hQDef, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, hPSelfAdjoint,
      Matrix.one_mul, Matrix.mul_one]
  have hQIdempotent : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [hQDef]; noncomm_ring
      _ = Q := by rw [hPIdempotent, hQDef]; abel
  obtain ⟨D, hDDef⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [hDDef]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [hQSelfAdjoint]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [hASelfAdjoint, hQIdempotent]; simp only [Matrix.mul_assoc]
  have hTraceEq9 : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hConjPosSemidef : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, hQuadForm⟩ := trace_mul_posDef_posSemidef_nonneg hG.inv hConjPosSemidef
  refine ⟨hTraceEq9 ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := eq_zero_of_conj_posDef_eq_zero hH (hQuadForm (hTraceEq9 ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← hQDef, ← hDDef, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end Siegel2.AnalyticUniformization
