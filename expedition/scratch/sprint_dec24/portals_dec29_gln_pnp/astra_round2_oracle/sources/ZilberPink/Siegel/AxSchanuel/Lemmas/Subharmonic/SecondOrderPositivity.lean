import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private theorem trace_posDef_mul_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have hterm : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have htr : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [hv, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨htr ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have hYv : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [hv, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (hYv i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have hXu : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X hXu, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem eq_zero_of_transpose_mul_mul_self {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have hv : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have hzero : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [hzero, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (hv (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem projection_second_order_positivity : K1a := by
  intro p r _ _ _ _ H A B hH hHA hB
  have hHt : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hAt : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := hHA
    rwa [transpose_mul, hHt] at h
  obtain ⟨G, hGdef⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← hGdef] at h
  have hGu : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGt : Gᵀ = G := by rw [hGdef, transpose_mul, transpose_mul, hHt, transpose_transpose, Matrix.mul_assoc]
  have hGit : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGt]
  obtain ⟨P, hPdef⟩ : ∃ P, P = prj H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [hPdef, hGdef]; rfl
  rw [← hPdef]
  have hPP : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← hGdef, nonsing_inv_mul G hGu, Matrix.mul_one, hP]
  have hPtH : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, hHt, hGit, Matrix.mul_assoc]
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← hQdef]
  have hQtH : Qᵀ * H = H * Q := by
    rw [hQdef, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, hPtH,
      Matrix.one_mul, Matrix.mul_one]
  have hQQ : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [hQdef]; noncomm_ring
      _ = Q := by rw [hPP, hQdef]; abel
  obtain ⟨D, hDdef⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [hDdef]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [hQtH]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [hAt, hQQ]; simp only [Matrix.mul_assoc]
  have htr : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hYpsd : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, hzero⟩ := trace_posDef_mul_posSemidef hG.inv hYpsd
  refine ⟨htr ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := eq_zero_of_transpose_mul_mul_self hH (hzero (htr ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← hQdef, ← hDdef, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end SiegelZilberPink.AxSchanuelOnArc
