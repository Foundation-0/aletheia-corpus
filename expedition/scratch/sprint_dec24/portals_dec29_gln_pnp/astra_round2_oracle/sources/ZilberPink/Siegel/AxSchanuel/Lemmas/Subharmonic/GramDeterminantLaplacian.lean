import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma matrixAnalyticOnNhd_const {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : MatrixAnalyticOnNhd ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma matrixDeriv_const {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : entrywiseDirectionalDeriv ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [entrywiseDirectionalDeriv]

private lemma matrixDeriv_neg_direction {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    entrywiseDirectionalDeriv ℝ f z (-v) = -entrywiseDirectionalDeriv ℝ f z v := by
  ext i j
  simp [entrywiseDirectionalDeriv]

private lemma matrixDeriv_neg_fun {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    entrywiseDirectionalDeriv ℝ (fun y => -f y) z v = -entrywiseDirectionalDeriv ℝ f z v := by
  ext i j
  simp [entrywiseDirectionalDeriv, Matrix.neg_apply, fderiv_fun_neg]

private lemma fderiv_trace {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : MatrixAnalyticOnNhd ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (entrywiseDirectionalDeriv ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [entrywiseDirectionalDeriv]

private lemma gram_posDef {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma gram_matrixAnalyticOnNhd_and_dM {p r : Type} [Fintype p] (hU1 : U1) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : MatrixAnalyticOnNhd ℝ H {z}) : MatrixAnalyticOnNhd ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, entrywiseDirectionalDeriv ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * entrywiseDirectionalDeriv ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := hU1 ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (matrixAnalyticOnNhd_const _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (matrixAnalyticOnNhd_const _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, matrixDeriv_const, matrixDeriv_const]
  simp

private lemma prj_matrixAnalyticOnNhd_and_dM {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (hU1 : U1) (hU2 : U2) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : MatrixAnalyticOnNhd ℝ H {z}) (hdet : (Bᵀ * H z * B).det ≠ 0) :
    MatrixAnalyticOnNhd ℝ (fun y => prj (H y) B) {z} ∧ ∀ v, entrywiseDirectionalDeriv ℝ (fun y => prj (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * entrywiseDirectionalDeriv ℝ H z v * (1 - prj (H z) B) := by
  obtain ⟨h1, -, h3⟩ := hU1 ℝ ℂ {z}
  obtain ⟨aG, dG⟩ := gram_matrixAnalyticOnNhd_and_dM hU1 B hH
  have aGi : MatrixAnalyticOnNhd ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hdet
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (matrixAnalyticOnNhd_const _ _) aGi
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (matrixAnalyticOnNhd_const _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have dGi := (hU2 ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG hdet).1
  show entrywiseDirectionalDeriv ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    matrixDeriv_const, matrixDeriv_const, dGi, dG]
  simp only [prj, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma fderiv_log_det_gram {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (hU1 : U1) (hU2 : U2) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : MatrixAnalyticOnNhd ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, entrywiseDirectionalDeriv ℝ H z w = H z * entrywiseDirectionalDeriv ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => logGramDet (H u) B) z w = (prj (H z) B * entrywiseDirectionalDeriv ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := hU1 ℝ ℂ {z}
  obtain ⟨aG, dG⟩ := gram_matrixAnalyticOnNhd_and_dM hU1 B hH
  have hdpos := (gram_posDef B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have hlog := (hdiff.hasFDerivAt.log hdpos.ne').fderiv
  simp only [logGramDet]
  rw [hlog, FunLike.coe_smul, Pi.smul_apply, (hU2 ℝ ℂ r _ z w aG hdpos.ne').2, dG, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul]
  set A := entrywiseDirectionalDeriv ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [prj, Matrix.mul_assoc]

private lemma fderiv_trace_prj {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (hU1 : U1) (hU2 : U2) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : MatrixAnalyticOnNhd ℝ H {z}) (hK : MatrixAnalyticOnNhd ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, entrywiseDirectionalDeriv ℝ H z w = H z * entrywiseDirectionalDeriv ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (prj (H u) B * entrywiseDirectionalDeriv ℝ K u (I * w)).trace) z w =
      (prj (H z) B * entrywiseDirectionalDeriv ℝ K z (I * w) * (1 - prj (H z) B) * entrywiseDirectionalDeriv ℝ K z (I * w)).trace +
      (prj (H z) B * entrywiseDirectionalDeriv ℝ (fun u => entrywiseDirectionalDeriv ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := hU1 ℝ ℂ {z}
  have hdet := (gram_posDef B hpos hB).det_pos.ne'
  obtain ⟨aP, dP⟩ := prj_matrixAnalyticOnNhd_and_dM hU1 hU2 B hH hdet
  have aA := (h2 p p K hK (I * w)).1
  obtain ⟨aM, dMM⟩ := h1 p p p _ _ aP aA
  rw [fderiv_trace aM, dMM z (Set.mem_singleton z), dP, hHK, Matrix.trace_add]
  congr 1
  simp only [prj, Matrix.mul_assoc]

private lemma matrixDeriv_isSymm {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (entrywiseDirectionalDeriv ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [entrywiseDirectionalDeriv, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem K1_of_holds : K1_of := by
  intro hU1 hU2 hK1a p r _ _ _ _ H K B u0 hH hK hev hB
  have evA : ∀ {F : ℂ → Matrix p p ℝ}, MatrixAnalyticOnNhd ℝ F {u0} → ∀ᶠ u in 𝓝 u0, MatrixAnalyticOnNhd ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have hev' := (evA hH).and hev
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => logGramDet (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (prj (H u) B * entrywiseDirectionalDeriv ℝ K u (I * w)).trace := fun w =>
    hev'.mono fun u hu => fderiv_log_det_gram hU1 hU2 B hu.1 hu.2.1 hu.2.2 hB w
  have hpos0 : (H u0).PosDef := hev.self_of_nhds.1
  have hHK0 := hev.self_of_nhds.2
  have hsec : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => logGramDet (H u) B) z w) u0 w =
      (prj (H u0) B * entrywiseDirectionalDeriv ℝ K u0 (I * w) * (1 - prj (H u0) B) * entrywiseDirectionalDeriv ℝ K u0 (I * w)).trace +
      (prj (H u0) B * entrywiseDirectionalDeriv ℝ (fun u => entrywiseDirectionalDeriv ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, fderiv_trace_prj hU1 hU2 B hH hK hpos0 hHK0 hB w]
  have hmix : entrywiseDirectionalDeriv ℝ (fun u => entrywiseDirectionalDeriv ℝ K u (I * I)) u0 I = -entrywiseDirectionalDeriv ℝ (fun u => entrywiseDirectionalDeriv ℝ K u (I * 1)) u0 1 := by
    have h2 := ((hU1 ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, matrixDeriv_neg_direction]
    rw [matrixDeriv_neg_fun, h2]
  have hsym : ∀ w, (H u0 * entrywiseDirectionalDeriv ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← hHK0 w]
    exact matrixDeriv_isSymm (hev.mono fun u hu => hu.1) w
  obtain ⟨hY0, -⟩ := hK1a p r (H u0) _ B hpos0 (hsym 1) hB
  obtain ⟨hZ0, hZ⟩ := hK1a p r (H u0) _ B hpos0 (hsym I) hB
  have hlap : lap (fun u => logGramDet (H u) B) u0 =
      (prj (H u0) B * entrywiseDirectionalDeriv ℝ K u0 (I * 1) * (1 - prj (H u0) B) * entrywiseDirectionalDeriv ℝ K u0 (I * 1)).trace +
      (prj (H u0) B * entrywiseDirectionalDeriv ℝ K u0 (I * I) * (1 - prj (H u0) B) * entrywiseDirectionalDeriv ℝ K u0 (I * I)).trace := by
    simp only [lap]
    rw [hsec 1, hsec I, hmix, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨hlap ▸ add_nonneg hY0 hZ0, fun h0 => ?_⟩
  rw [hlap] at h0
  obtain ⟨C, hC⟩ := hZ (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, matrixDeriv_neg_direction, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end SiegelZilberPink.AxSchanuelOnArc
