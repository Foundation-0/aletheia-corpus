/- Reading edition
Establishes algebraic closure rules for vector-valued polynomial maps over a chart,
real-derivative formulas for real and imaginary parts, norm facts for 2πi, and builds
frame-reduced charts from injective modular coordinates.
-/

import Mathlib
import P.AdditionalResults.D.DefinableChartsAndModularIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace ModularStripCharts

section basic
variable {X : Type} {C : LocalAlgebraicChart X}

theorem constantLift (d : ℕ) (c : ℝ) : ArithmeticCompatibleForms C d (fun _ => c) := (ArithmeticCompatibleForms.const c).mono (Nat.zero_le d)

theorem of_pointwise_eq2 {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : ArithmeticCompatibleForms C d f) : ArithmeticCompatibleForms C d g :=
  hf.congr (fun x _ => h x)

theorem const_mul4 {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : ArithmeticCompatibleForms C d f) : ArithmeticCompatibleForms C d (fun x => c * f x) :=
  ((ArithmeticCompatibleForms.const c).mul hf).mono (by omega)

theorem sub2 {d : ℕ} {f g : X → ℝ} (hf : ArithmeticCompatibleForms C d f) (hg : ArithmeticCompatibleForms C d g) : ArithmeticCompatibleForms C d (fun x => f x - g x) :=
  of_pointwise_eq2 (fun x => by ring) (hf.add (const_mul4 (-1) hg))

theorem complex_right_base_supplement {d : ℕ} {f : X → ℂ} :
    IsPolyMap C d f ↔ ArithmeticCompatibleForms C d (fun x => (f x).re) ∧ ArithmeticCompatibleForms C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine of_pointwise_eq2 (fun x => ?_) ((const_mul4 (l 1) h.1).add (const_mul4 (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem mul8 {d e : ℕ} {f g : X → ℂ} (hf : IsPolyMap C d f) (hg : IsPolyMap C e g) :
    IsPolyMap C (d + e) (fun x => f x * g x) := by
  rw [complex_right_base_supplement] at *
  exact ⟨of_pointwise_eq2 (fun x => Complex.mul_re _ _) (sub2 (hf.1.mul hg.1) (hf.2.mul hg.2)),
    of_pointwise_eq2 (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem isPolyMap_const (d : ℕ) (c : ℂ) : IsPolyMap C d (fun _ => c) := fun l => constantLift d (l c)

theorem isPolyMap_sub {d : ℕ} {f g : X → ℂ} (hf : IsPolyMap C d f) (hg : IsPolyMap C d g) :
    IsPolyMap C d (fun x => f x - g x) := fun l => of_pointwise_eq2 (fun x => by simp) (sub2 (hf l) (hg l))

theorem isPolyMap_mono {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : IsPolyMap C d f) : IsPolyMap C e f :=
  fun l => (hf l).mono h

theorem isPolyMap_congr {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : IsPolyMap C d f) : IsPolyMap C d g :=
  fun l => of_pointwise_eq2 (fun x => by rw [h x]) (hf l)

theorem up {D : LocalAlgebraicChart X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : ArithmeticCompatibleForms C d f) :
    ArithmeticCompatibleForms D d f := by
  induction hf with
  | const c => exact ArithmeticCompatibleForms.const c
  | gen hg => exact ArithmeticCompatibleForms.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem isPolyMap_ext_of_generators {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    IsPolyMap (C.ext ℂ) 1 (fun p => f p.1) :=
  complex_right_base_supplement.2 ⟨ArithmeticCompatibleForms.gen (Or.inl ⟨_, h1, rfl⟩), ArithmeticCompatibleForms.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem isPolyMap_ext_coord : IsPolyMap (C.ext ℂ) 1 (fun p => p.2) := fun l => ArithmeticCompatibleForms.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem hTailBound {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem hMapAux4 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem theta_congruence_up_to_sign {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(hTailBound h).fderiv]; rfl

theorem fderiv_im_apply {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(hMapAux4 h).fderiv]; rfl

theorem norm_twoPiI : ‖twoPiI‖ = 2 * Real.pi := by
  simp [twoPiI, abs_of_pos Real.pi_pos]

theorem six_le_norm_twoPiI : 6 ≤ ‖twoPiI‖ := by rw [norm_twoPiI]; linarith [Real.pi_gt_three]

theorem norm_twoPiI_le_seven : ‖twoPiI‖ ≤ 7 := by rw [norm_twoPiI]; linarith [Real.pi_lt_d2]

theorem twoPiI_ne_zero : twoPiI ≠ 0 := norm_pos_iff.1 (by linarith [six_le_norm_twoPiI])

theorem contDiffOn_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem contDiffOn_re_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_of_differentiableOn hU hf)

theorem contDiffOn_im_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_of_differentiableOn hU hf)

theorem frame_derivs_poly_of_deriv_form {D : LocalAlgebraicChart ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, widthBound z ≠ 0 ∧ HasDerivAt f (twoPiI * widthBound z * F z) z) (hF : IsPolyMap D α F) (e : ℂ) :
    ArithmeticCompatibleForms D α (fun z => fderiv ℝ (fun w => (f w).re) z (etaFrame z e)) ∧
      ArithmeticCompatibleForms D α (fun z => fderiv ℝ (fun w => (f w).im) z (etaFrame z e)) := by
  have h := complex_right_base_supplement.1 (mul8 hF (isPolyMap_const 0 e))
  have k : ∀ z ∈ D.U, twoPiI * widthBound z * F z * etaFrame z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := twoPiI_ne_zero
    simp only [etaFrame, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [theta_congruence_up_to_sign (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [fderiv_im_apply (hs z hz).2, k z hz]⟩

def modularChart (U : Set ℂ) : LocalAlgebraicChart ℂ :=
  ⟨U, {fun z => (hComp10 z).re, fun z => (hComp10 z).im, fun z => (complex_rho_grade_two_blocks z).re, fun z => (complex_rho_grade_two_blocks z).im}⟩

structure FrameReduction (D : LocalAlgebraicChart ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ ModularUnlikelyIntersections.upperHalf
  smooth : IsCOneChart D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, ArithmeticCompatibleForms D 3 (fun z => fderiv ℝ g z (etaFrame z e))
  gen : (modularChart D.U).G ⊆ D.G

theorem two_pow_mono (U : Set ℂ) : IsPolyMap (modularChart U) 1 complex_rho_grade_two_blocks :=
  complex_right_base_supplement.2 ⟨ArithmeticCompatibleForms.gen (by simp [modularChart]), ArithmeticCompatibleForms.gen (by simp [modularChart])⟩

theorem hStep16 (U : Set ℂ) : IsPolyMap (modularChart U) 1 hComp10 :=
  complex_right_base_supplement.2 ⟨ArithmeticCompatibleForms.gen (by simp [modularChart]), ArithmeticCompatibleForms.gen (by simp [modularChart])⟩

theorem frame_reduction_of_injective_coord (h0 : ModularDifferentialIdentities) (hd : ChartClosureRules) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ ModularUnlikelyIntersections.upperHalf)
    (h : (InjOn complex_rho_grade_two_blocks U ∧ ∀ z ∈ U, hComp10 z ≠ 0) ∨ (InjOn hComp10 U ∧ ∀ z ∈ U, complex_rho_grade_two_blocks z ≠ 0)) : FrameReduction (modularChart U) 5 := by
  have s0 : ∀ z ∈ U, widthBound z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have hCubicIdentityOnU : ∀ z ∈ U, complex_rho_grade_two_blocks z ^ 3 - hComp10 z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt complex_rho_grade_two_blocks (twoPiI * widthBound z * (-hComp10 z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have hDerivOnU : ∀ z ∈ U, HasDerivAt hComp10 (twoPiI * widthBound z * (-complex_rho_grade_two_blocks z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ complex_rho_grade_two_blocks U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ hComp10 U := fun z hz => (hDerivOnU z hz).differentiableAt.differentiableWithinAt
  have hLocalCondition := twoPiI_ne_zero
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [contDiffOn_re_of_differentiableOn hU d3, contDiffOn_im_of_differentiableOn hU d3, contDiffOn_re_of_differentiableOn hU d2, contDiffOn_im_of_differentiableOn hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have exists_injective_family_of_distinct_fibers := hd.2.1 U complex_rho_grade_two_blocks hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [hLocalCondition, s0 z hz, hn z hz]
      have hRealParts : IsCOneChart (⟨U, {fun z => (complex_rho_grade_two_blocks z).re, fun z => (complex_rho_grade_two_blocks z).im}⟩ : LocalAlgebraicChart ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [contDiffOn_re_of_differentiableOn hU d2, contDiffOn_im_of_differentiableOn hU d2]⟩
      have x1 := isPolyMap_ext_of_generators (C := ⟨U, {fun z => (complex_rho_grade_two_blocks z).re, fun z => (complex_rho_grade_two_blocks z).im}⟩) (f := complex_rho_grade_two_blocks) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 hRealParts exists_injective_family_of_distinct_fibers).2.1 hComp10 (fun p => complex_rho_grade_two_blocks p.1 * complex_rho_grade_two_blocks p.1 * complex_rho_grade_two_blocks p.1 - p.2 * p.2 - 1728) (contDiffOn_of_differentiableOn hU d3)
        (isPolyMap_sub (isPolyMap_sub (mul8 (mul8 x1 x1) x1) (isPolyMap_mono (by norm_num) (mul8 isPolyMap_ext_coord isPolyMap_ext_coord))) (isPolyMap_const 3 _))
        fun z hz => ⟨by linear_combination hCubicIdentityOnU z hz, -(1 * hComp10 z + hComp10 z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (hComp10 z)).fun_mul (hasDerivAt_id' (hComp10 z))).const_sub
            (complex_rho_grade_two_blocks z * complex_rho_grade_two_blocks z * complex_rho_grade_two_blocks z)).sub_const 1728⟩
    · have exists_injective_family_of_distinct_fibers := hd.2.1 U hComp10 hU d3 hi fun z hz => by
        rw [(hDerivOnU z hz).deriv]; simp [hLocalCondition, s0 z hz, hn z hz]
      have hRealParts : IsCOneChart (⟨U, {fun z => (hComp10 z).re, fun z => (hComp10 z).im}⟩ : LocalAlgebraicChart ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [contDiffOn_re_of_differentiableOn hU d3, contDiffOn_im_of_differentiableOn hU d3]⟩
      have x1 := isPolyMap_ext_of_generators (C := ⟨U, {fun z => (hComp10 z).re, fun z => (hComp10 z).im}⟩) (f := hComp10) (by simp) (by simp)
      have hCubicRelation := (hd.2.2 _ 0 3 hRealParts exists_injective_family_of_distinct_fibers).2.1 complex_rho_grade_two_blocks (fun p => p.2 ^ 3 - hComp10 p.1 * hComp10 p.1 - 1728) (contDiffOn_of_differentiableOn hU d2)
        (isPolyMap_sub (isPolyMap_sub (isPolyMap_congr (fun p => by ring) (mul8 (mul8 isPolyMap_ext_coord isPolyMap_ext_coord) isPolyMap_ext_coord))
          (isPolyMap_mono (by norm_num) (mul8 x1 x1))) (isPolyMap_const 3 _))
        fun z hz => ⟨by linear_combination hCubicIdentityOnU z hz, ((3 : ℕ) : ℂ) * complex_rho_grade_two_blocks z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (complex_rho_grade_two_blocks z)).sub_const (hComp10 z * hComp10 z)).sub_const 1728⟩
      have : modularChart U = (⟨U, {fun z => (hComp10 z).re, fun z => (hComp10 z).im}⟩ : LocalAlgebraicChart ℂ).adjoinComplex complex_rho_grade_two_blocks := by
        simp only [modularChart, LocalAlgebraicChart.adjoinComplex]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact hCubicRelation
  · have a2 := frame_derivs_poly_of_deriv_form (D := modularChart U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (isPolyMap_congr (fun z => by ring) (isPolyMap_mono (by norm_num) (mul8 (hStep16 U) (isPolyMap_const 0 (-1 / 3)))))
    have a3 := frame_derivs_poly_of_deriv_form (D := modularChart U) (α := 3) (fun z hz => ⟨s0 z hz, hDerivOnU z hz⟩)
      (isPolyMap_congr (fun z => by ring) (isPolyMap_mono (by norm_num) (mul8 (mul8 (two_pow_mono U) (two_pow_mono U)) (isPolyMap_const 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end ModularStripCharts

end

end EffectiveZilberPink.K
