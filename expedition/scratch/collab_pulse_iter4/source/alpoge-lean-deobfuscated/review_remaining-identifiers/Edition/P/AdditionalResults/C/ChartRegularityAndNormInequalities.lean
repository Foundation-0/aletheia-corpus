/- Reading edition
Shows polynomial functions on smooth charts are differentiable and differentiate along the
η frame, packages chart upgrade data, gives compactness criteria, and proves elementary
complex norm inequalities.
-/

import Mathlib
import P.AdditionalResults.P.PolyMapCalculusAndModularFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace ModularStripCharts

section Transformation
variable {C : LocalAlgebraicChart ℂ}

theorem contDiffOn_of_controlled (hC : IsCOneChart C) {d : ℕ} {f : ℂ → ℝ} (hf : ArithmeticCompatibleForms C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem differentiableAt_of_poly (hC : IsCOneChart C) {d : ℕ} {f : ℂ → ℝ} (hf : ArithmeticCompatibleForms C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((contDiffOn_of_controlled hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem fderiv_apply_controlled {α : ℕ} (hC : IsCOneChart C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, ArithmeticCompatibleForms C α (fun x => fderiv ℝ g x (etaFrame x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : ArithmeticCompatibleForms C d f) (e : ℂ) : ArithmeticCompatibleForms C (d + α) (fun x => fderiv ℝ f x (etaFrame x e)) := by
  induction hf with
  | const c => exact of_pointwise_eq2 (fun x => by simp) (constantLift _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (differentiableAt_of_poly hC h1 hx) (differentiableAt_of_poly hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (differentiableAt_of_poly hC h1 hx) (differentiableAt_of_poly hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end Transformation

def AuxiliaryFunctionData (D : LocalAlgebraicChart ℂ) : Prop :=
  ∃ (hyPos lam hLamBound8 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), IsPolyMap D 2 hyPos ∧ IsPolyMap D 2 lam ∧ IsPolyMap D 2 hLamBound8 ∧
    DifferentiableOn ℂ hyPos D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, ArithmeticCompatibleForms D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * hLamBound8 z = 1 ∧ ‖(taggedConsistencyRows z - hyPos z) * hLamBound8 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * widthBound z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(twoPiI * hParam3 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * widthBound w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * widthBound w * (taggedConsistencyRows w - hyPos w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem re_or_im_fderiv_ne_zero {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [theta_congruence_up_to_sign h, fderiv_im_apply h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem exists_good_domain_of_frame (h0 : ModularDifferentialIdentities) (hd : ChartClosureRules) {D : LocalAlgebraicChart ℂ} {n : ℕ} (hD : FrameReduction D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (twistedBlock : ArithmeticCompatibleForms D 2 h) (dominanceTransferBound : ArithmeticCompatibleForms D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (hNnNonneg : ∀ z, 0 ≤ nn z)
    (isCompact_sublevel_add_inv : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : AuxiliaryFunctionData D) :
    ∃ D', unitMonomialSupport D' ∧ D'.U = D.U := by
  let D' : LocalAlgebraicChart ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, ArithmeticCompatibleForms D d f → ArithmeticCompatibleForms D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, ArithmeticCompatibleForms (modularChart D.U) d f → ArithmeticCompatibleForms D' d f :=
    fun hf => u (up (C := modularChart D.U) (D := D) subset_rfl hD.gen hf)
  have gi : ArithmeticCompatibleForms D' 1 (fun z => (h z)⁻¹) := ArithmeticCompatibleForms.gen (mem_insert _ _)
  have hSmooth : IsCOneChart D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (contDiffOn_of_controlled hD.smooth twistedBlock).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have hAux := twoPiI_ne_zero
  refine ⟨D', ⟨hD.sub, ?_, ⟨hSmooth, ?_, ?_, ?_, ?_⟩, fun l => u0 (two_pow_mono _ l), fun l => u0 (hStep16 _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h twistedBlock fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 hSmooth b).1 100 (by omega)
  · intro z hz
    have : (twoPiI * widthBound z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hAux (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (fderiv_apply_controlled hD.smooth hD.fr twistedBlock e)
      refine (((const_mul4 (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (differentiableAt_of_poly hD.smooth twistedBlock hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u dominanceTransferBound).add (gi.mono (by norm_num))).mono (by norm_num), ?_, isCompact_sublevel_add_inv⟩
    exact fun z hz => add_nonneg (hNnNonneg z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, hS, -, -, e2, hE, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (modularChart D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : hComp10 z = 0
    · have k2 : complex_rho_grade_two_blocks z ≠ 0 := by
        intro k2
        rw [k, k2] at hS
        norm_num at hS
      rcases re_or_im_fderiv_ne_zero hE (by simp [hAux, s0, k2]) hζ with a | a
      exacts [⟨_, mem _ (by simp [modularChart]), a⟩, ⟨_, mem _ (by simp [modularChart]), a⟩]
    · rcases re_or_im_fderiv_ne_zero e2 (by simp [hAux, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [modularChart]), a⟩, ⟨_, mem _ (by simp [modularChart]), a⟩]
  · obtain ⟨hyPos, lam, hLamBound8, a, g, a1, a2, a3, hA4, hA5, hA6, a7⟩ := ex
    exact ⟨hyPos, lam, hLamBound8, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), hA4, hA5,
      fun i => u (hA6 i), a7⟩

theorem isCompact_sublevel_add_inv {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (hOSubK : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (hBoundedSublevel : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((hBoundedSublevel R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨hOSubK a, b.le⟩, hOSubK a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨hOSubK a, by linarith [inv_pos.2 b]⟩

theorem isOpen_pos_subset {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem norm_expTwoPiI2 (z : ℂ) : ‖ModularUnlikelyIntersections.expTwoPiI z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [ModularUnlikelyIntersections.expTwoPiI, Complex.norm_exp]
  simp

theorem norm_mul_le_of_le2 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_add_le_of_le4 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem norm_le_one_add_of_near_one {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem one_sub_le_norm_of_near_one {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end ModularStripCharts

end

end EffectiveZilberPink.K
