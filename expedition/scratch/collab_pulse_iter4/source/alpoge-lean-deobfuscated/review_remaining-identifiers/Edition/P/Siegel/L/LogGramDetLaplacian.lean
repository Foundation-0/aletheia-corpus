/- Reading edition
Computes first and second derivatives of log det(BᵀHB) via an oblique projection, under
positivity and a compatibility condition, to relate its Laplacian to adjoint pairs of
derivative matrices.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma analyticOn_const_matrix {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : matrixAnalyticOn ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma fderiv_const_matrix {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : hNoPrimeFactor ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [hNoPrimeFactor]

private lemma matrixDeriv_neg_dir {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    hNoPrimeFactor ℝ f z (-v) = -hNoPrimeFactor ℝ f z v := by
  ext i j
  simp [hNoPrimeFactor]

private lemma matrixDeriv_neg {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    hNoPrimeFactor ℝ (fun y => -f y) z v = -hNoPrimeFactor ℝ f z v := by
  ext i j
  simp [hNoPrimeFactor, Matrix.neg_apply, fderiv_fun_neg]

private lemma fderiv_trace {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : matrixAnalyticOn ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (hNoPrimeFactor ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [hNoPrimeFactor]

private lemma gram_posDef_of_injective {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma gram_analytic_and_deriv {p r : Type} [Fintype p] (hUnitNondegenerate : hNeg) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrixAnalyticOn ℝ H {z}) : matrixAnalyticOn ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, hNoPrimeFactor ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * hNoPrimeFactor ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := hUnitNondegenerate ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (analyticOn_const_matrix _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (analyticOn_const_matrix _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, fderiv_const_matrix, fderiv_const_matrix]
  simp

private lemma projection_analytic_and_deriv {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (hUnitNondegenerate : hNeg) (hNorm9 : MatrixInvDetDerivative) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : matrixAnalyticOn ℝ H {z}) (hDetNe31 : (Bᵀ * H z * B).det ≠ 0) :
    matrixAnalyticOn ℝ (fun y => projectionMatrix (H y) B) {z} ∧ ∀ v, hNoPrimeFactor ℝ (fun y => projectionMatrix (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * hNoPrimeFactor ℝ H z v * (1 - projectionMatrix (H z) B) := by
  obtain ⟨h1, -, h3⟩ := hUnitNondegenerate ℝ ℂ {z}
  obtain ⟨aG, hGradEq⟩ := gram_analytic_and_deriv hUnitNondegenerate B hH
  have hContInv2 : matrixAnalyticOn ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hDetNe31
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (analyticOn_const_matrix _ _) hContInv2
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (analyticOn_const_matrix _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have hDerivInv := (hNorm9 ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG hDetNe31).1
  show hNoPrimeFactor ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    fderiv_const_matrix, fderiv_const_matrix, hDerivInv, hGradEq]
  simp only [projectionMatrix, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma fderiv_logGramDet {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (hUnitNondegenerate : hNeg) (hNorm9 : MatrixInvDetDerivative) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrixAnalyticOn ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, hNoPrimeFactor ℝ H z w = H z * hNoPrimeFactor ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => logGramDet (H u) B) z w = (projectionMatrix (H z) B * hNoPrimeFactor ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := hUnitNondegenerate ℝ ℂ {z}
  obtain ⟨aG, hGradEq⟩ := gram_analytic_and_deriv hUnitNondegenerate B hH
  have hDetPos := (gram_posDef_of_injective B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have hLogDeriv := (hdiff.hasFDerivAt.log hDetPos.ne').fderiv
  simp only [logGramDet]
  rw [hLogDeriv, FunLike.coe_smul, Pi.smul_apply, (hNorm9 ℝ ℂ r _ z w aG hDetPos.ne').2, hGradEq, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hDetPos.ne', one_mul]
  set A := hNoPrimeFactor ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [projectionMatrix, Matrix.mul_assoc]

private lemma second_deriv_logGramDet {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (hUnitNondegenerate : hNeg) (hNorm9 : MatrixInvDetDerivative) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : matrixAnalyticOn ℝ H {z}) (hK : matrixAnalyticOn ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, hNoPrimeFactor ℝ H z w = H z * hNoPrimeFactor ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (projectionMatrix (H u) B * hNoPrimeFactor ℝ K u (I * w)).trace) z w =
      (projectionMatrix (H z) B * hNoPrimeFactor ℝ K z (I * w) * (1 - projectionMatrix (H z) B) * hNoPrimeFactor ℝ K z (I * w)).trace +
      (projectionMatrix (H z) B * hNoPrimeFactor ℝ (fun u => hNoPrimeFactor ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := hUnitNondegenerate ℝ ℂ {z}
  have hDetNe31 := (gram_posDef_of_injective B hpos hB).det_pos.ne'
  obtain ⟨chainWeight, hTraceEq⟩ := projection_analytic_and_deriv hUnitNondegenerate hNorm9 B hH hDetNe31
  have hKSpec := (h2 p p K hK (I * w)).1
  obtain ⟨hFirstPart, hPointEq⟩ := h1 p p p _ _ chainWeight hKSpec
  rw [fderiv_trace hFirstPart, hPointEq z (Set.mem_singleton z), hTraceEq, hHK, Matrix.trace_add]
  congr 1
  simp only [projectionMatrix, Matrix.mul_assoc]

private lemma matrixDeriv_isSymm_of_posDef {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (hNoPrimeFactor ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [hNoPrimeFactor, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem log_gram_det_laplacian_pairs : prime_ideal_trdeg_properties := by
  intro hUnitNondegenerate hNorm9 exists_cholesky p r _ _ _ _ H K B u0 hH hK hHK2 hB
  have hEventuallyAt : ∀ {F : ℂ → Matrix p p ℝ}, matrixAnalyticOn ℝ F {u0} → ∀ᶠ u in 𝓝 u0, matrixAnalyticOn ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have hEventualBoth := (hEventuallyAt hH).and hHK2
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => logGramDet (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (projectionMatrix (H u) B * hNoPrimeFactor ℝ K u (I * w)).trace := fun w =>
    hEventualBoth.mono fun u hu => fderiv_logGramDet hUnitNondegenerate hNorm9 B hu.1 hu.2.1 hu.2.2 hB w
  have hPosDefU0 : (H u0).PosDef := hHK2.self_of_nhds.1
  have hSelf2 := hHK2.self_of_nhds.2
  have hSecondDeriv : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => logGramDet (H u) B) z w) u0 w =
      (projectionMatrix (H u0) B * hNoPrimeFactor ℝ K u0 (I * w) * (1 - projectionMatrix (H u0) B) * hNoPrimeFactor ℝ K u0 (I * w)).trace +
      (projectionMatrix (H u0) B * hNoPrimeFactor ℝ (fun u => hNoPrimeFactor ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, second_deriv_logGramDet hUnitNondegenerate hNorm9 B hH hK hPosDefU0 hSelf2 hB w]
  have hDerivI : hNoPrimeFactor ℝ (fun u => hNoPrimeFactor ℝ K u (I * I)) u0 I = -hNoPrimeFactor ℝ (fun u => hNoPrimeFactor ℝ K u (I * 1)) u0 1 := by
    have h2 := ((hUnitNondegenerate ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, matrixDeriv_neg_dir]
    rw [matrixDeriv_neg, h2]
  have hsym : ∀ w, (H u0 * hNoPrimeFactor ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← hSelf2 w]
    exact matrixDeriv_isSymm_of_posDef (hHK2.mono fun u hu => hu.1) w
  obtain ⟨hCholOne, -⟩ := exists_cholesky p r (H u0) _ B hPosDefU0 (hsym 1) hB
  obtain ⟨hCholI, hCholISecond⟩ := exists_cholesky p r (H u0) _ B hPosDefU0 (hsym I) hB
  have hHessEq : laplacian2 (fun u => logGramDet (H u) B) u0 =
      (projectionMatrix (H u0) B * hNoPrimeFactor ℝ K u0 (I * 1) * (1 - projectionMatrix (H u0) B) * hNoPrimeFactor ℝ K u0 (I * 1)).trace +
      (projectionMatrix (H u0) B * hNoPrimeFactor ℝ K u0 (I * I) * (1 - projectionMatrix (H u0) B) * hNoPrimeFactor ℝ K u0 (I * I)).trace := by
    simp only [laplacian2]
    rw [hSecondDeriv 1, hSecondDeriv I, hDerivI, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨hHessEq ▸ add_nonneg hCholOne hCholI, fun h0 => ?_⟩
  rw [hHessEq] at h0
  obtain ⟨C, hC⟩ := hCholISecond (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, matrixDeriv_neg_dir, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end Siegel2.AnalyticUniformization
