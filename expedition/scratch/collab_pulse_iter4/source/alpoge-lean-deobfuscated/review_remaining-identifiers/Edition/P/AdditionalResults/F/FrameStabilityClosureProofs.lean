/- Reading edition
Proves that frame levels and argument-control data persist under inversion, products,
linear extensions, adjoining a function and restriction to positivity sets. These facts
establish the frame stability and chart closure rules.
-/

import Mathlib
import P.AdditionalResults.Z.ZeroCountTransferRules

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.FrameStability

open Metric Set Module Filter Topology ChartCalculus AckermannDomination AdjointBasics

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem is_compact_sublevel_inter {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (R : ℝ) :
    IsCompact {x | x ∈ K ∧ f x ≤ R} :=
  hK.of_isClosed_subset (hK.isClosed.isClosed_le hf continuousOn_const) fun _ hx => hx.1

theorem mass_normalized_level_invert {C : LocalAlgebraicChart X} {α e : ℕ} {ξ : X → X →L[ℝ] X} (h : AdmissibleFrame C α ξ) {g : X → ℝ}
    (hg : ArithmeticCompatibleForms C e g) : AdmissibleFrame (C.localize g) (α + e + 2) ξ := by
  have hS := h.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.boundedCoannihilator
  have hi : ArithmeticCompatibleForms (C.localize g) 1 (fun x => (g x)⁻¹) := .gen (Or.inl rfl)
  refine ⟨smooth_invert hS (cont_diff_on_of_chart_fn hS hg), fun x hx => h.bij x hx.1, ?_,
    ⟨fun x => ρ x + (g x)⁻¹ * (g x)⁻¹, .add (.mono (by omega) (chart_fn_of_invert g h1))
      (.mono (by omega) (.mul hi hi)), fun x hx => add_nonneg (h2 x hx.1) (mul_self_nonneg _),
      fun R => ?_⟩, fun x hx ζ hζ => ?_⟩
  · rintro f (rfl | hf) v
    · refine .congr (fun x hx => ?_) (.mono (by omega)
        (chart_fn_const_mul (.mul (.mul hi hi) (chart_fn_of_invert g (chart_fn_fderiv_frame h hg v))) (-1)))
      have := ((hasDerivAt_inv hx.2).comp_hasFDerivAt x (differentiable_at_of_chart_fn hS hg hx.1).hasFDerivAt).fderiv
      show fderiv ℝ ((fun y => y⁻¹) ∘ g) x _ = _
      rw [this]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, sq, mul_inv]
      ring
    · exact .mono (by omega) (chart_fn_of_invert g (h.frame f hf v))
  · have hc : ContinuousOn (fun x => 1 - g x * g x * (R - ρ x)) {x | x ∈ C.U ∧ ρ x ≤ R} :=
      (continuousOn_const.sub (((cont_diff_on_of_chart_fn hS hg).continuousOn.mul (cont_diff_on_of_chart_fn hS hg).continuousOn).mul
        (continuousOn_const.sub (cont_diff_on_of_chart_fn hS h1).continuousOn))).mono fun x hx => hx.1
    convert is_compact_sublevel_inter (h3 R) hc 0 using 1
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have e1 : g x * g x * ((g x)⁻¹ * (g x)⁻¹) = 1 := by field_simp
      have := mul_self_nonneg (g x)⁻¹
      have := mul_self_nonneg (g x)
      exact ⟨⟨a, by linarith⟩, by nlinarith⟩
    · rintro ⟨⟨a, b⟩, c⟩
      have hb : g x ≠ 0 := fun h0 => by rw [h0] at c; norm_num at c
      have e1 : (g x)⁻¹ * (g x)⁻¹ * (g x * g x) = 1 := by field_simp
      have e2 := mul_self_nonneg (g x)⁻¹
      refine ⟨⟨a, hb⟩, ?_⟩
      have hScaledLower := mul_le_mul_of_nonneg_left (show 1 ≤ g x * g x * (R - ρ x) by linarith) e2
      rw [← mul_assoc, e1] at hScaledLower
      show ρ x + (g x)⁻¹ * (g x)⁻¹ ≤ R
      linarith
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx.1 ζ hζ
    exact ⟨f, Or.inr hf, hf'⟩

theorem argument_control_invert {C : LocalAlgebraicChart X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : FiniteIndexZilberPink C α ξ K c) (g : X → ℝ)
    (hα : α ≤ α') : FiniteIndexZilberPink (C.localize g) α' ξ K c := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, h6⟩ := (argument_control_mono h hα).ex
  exact ⟨h.diff.mono fun _ hx => hx.1, μ, A, k, f, h1, h2.mono fun _ hx => hx.1, fun x hx => h3 x hx.1,
    fun e l => chart_fn_of_invert g (h4 e l), fun i => ⟨chart_fn_of_invert g (h5 i).1, fun x hx => (h5 i).2 x hx.1⟩,
    fun x hx => h6 x hx.1⟩

theorem chart_fn_comp_fst {X Y : Type} {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} {d : ℕ} {f : X → ℝ} (h : ArithmeticCompatibleForms C d f) :
    ArithmeticCompatibleForms (C.abelianProd D) d (fun p => f p.1) :=
  chart_fn_pullback (C := C) (D := C.abelianProd D) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem chart_fn_comp_snd {X Y : Type} {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} {d : ℕ} {f : Y → ℝ} (h : ArithmeticCompatibleForms D d f) :
    ArithmeticCompatibleForms (C.abelianProd D) d (fun p => f p.2) :=
  chart_fn_pullback (C := D) (D := C.abelianProd D) Prod.snd (fun _ hp => hp.2) (fun g hg => Or.inr ⟨g, hg, rfl⟩) h

theorem fderiv_comp_fst_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.1) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.1) p ζ = fderiv ℝ f p.1 ζ.1 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_fst).fderiv ζ

theorem fderiv_comp_snd_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.2) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.2) p ζ = fderiv ℝ f p.2 ζ.2 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_snd).fderiv ζ

theorem mass_normalized_level_prod {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} {α : ℕ} {ξ : X → X →L[ℝ] X} {η : Y → Y →L[ℝ] Y}
    (h : AdmissibleFrame C α ξ) (h' : AdmissibleFrame D α η) : AdmissibleFrame (C.abelianProd D) α (fun p => (ξ p.1).prodMap (η p.2)) := by
  have hS := smooth_prod h.smooth h'.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.boundedCoannihilator
  obtain ⟨ρ', hRhoPrimeForm, hRhoPrimeCondition, hRhoPrimeBound⟩ := h'.boundedCoannihilator
  have hP : ArithmeticCompatibleForms (C.abelianProd D) α (fun p => ρ p.1 + ρ' p.2) := .add (chart_fn_comp_fst h1) (chart_fn_comp_snd hRhoPrimeForm)
  refine ⟨hS, fun p hp => (h.bij _ hp.1).prodMap (h'.bij _ hp.2), ?_,
    ⟨_, hP, fun p hp => add_nonneg (h2 _ hp.1) (hRhoPrimeCondition _ hp.2), fun R => ?_⟩, fun p hp ζ hζ => ?_⟩
  · rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) v
    · exact .congr (fun p hp => fderiv_comp_fst_apply (differentiable_at_of_chart_fn h.smooth (.gen hg) hp.1) _) (chart_fn_comp_fst (h.frame g hg v.1))
    · exact .congr (fun p hp => fderiv_comp_snd_apply (differentiable_at_of_chart_fn h'.smooth (.gen hg) hp.2) _) (chart_fn_comp_snd (h'.frame g hg v.2))
  · convert is_compact_sublevel_inter ((h3 R).prod (hRhoPrimeBound R)) ((cont_diff_on_of_chart_fn hS hP).continuousOn.mono
      fun p hp => ⟨hp.1.1, hp.2.1⟩) R using 1
    ext p
    constructor
    · rintro ⟨a, b⟩
      have := h2 _ a.1
      have := hRhoPrimeCondition _ a.2
      exact ⟨⟨⟨a.1, by linarith⟩, ⟨a.2, by linarith⟩⟩, b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a.1.1, a.2.1⟩, b⟩
  · by_cases h0 : ζ.1 = 0
    · obtain ⟨g, hg, hg'⟩ := h'.sep _ hp.2 ζ.2 fun h => hζ (Prod.ext h0 h)
      exact ⟨_, Or.inr ⟨g, hg, rfl⟩, by rwa [fderiv_comp_snd_apply (differentiable_at_of_chart_fn h'.smooth (.gen hg) hp.2)]⟩
    · obtain ⟨g, hg, hg'⟩ := h.sep _ hp.1 ζ.1 h0
      exact ⟨_, Or.inl ⟨g, hg, rfl⟩, by rwa [fderiv_comp_fst_apply (differentiable_at_of_chart_fn h.smooth (.gen hg) hp.1)]⟩

theorem argument_control_prod_snd {C : LocalAlgebraicChart X} {D : LocalAlgebraicChart Y} {α K : ℕ} (ξ : X → X →L[ℝ] X) {η : Y → Y →L[ℝ] Y}
    (hD : IsCOneChart D) {c : Y → ℂ} (h : FiniteIndexZilberPink D α η K c) :
    FiniteIndexZilberPink (C.abelianProd D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2) := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, h6⟩ := h.ex
  refine ⟨h.diff.comp contDiff_snd.contDiffOn fun p hp => hp.2, fun p => μ p.2,
    fun p => (A p.2).comp (.snd ℝ X Y), k, fun i p => f i p.2, h1,
    h2.comp differentiable_snd.differentiableOn fun p hp => hp.2, fun p hp => ⟨(h3 _ hp.2).1, fun ζ => ?_⟩,
    fun e l => chart_fn_comp_snd (h4 e.2 l), fun i => ⟨chart_fn_comp_snd (h5 i).1, fun p hp => (h5 i).2 _ hp.2⟩,
    fun p hp ζ => ?_⟩
  · rw [fderiv_comp_snd_apply ((h.diff.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hp.2))]
    exact (h3 _ hp.2).2 _
  · rw [fderiv_comp_snd_apply (h2.differentiableAt (hD.1.mem_nhds hp.2))]
    simp only [fun i => fderiv_comp_snd_apply (X := X) (p := p) (differentiable_at_of_chart_fn hD (h5 i).1 hp.2) ζ]
    exact h6 _ hp.2 _

def ratio_scalar_descends (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : LocalAlgebraicChart Y :=
  ⟨univ, {h | ∃ l : Y →L[ℝ] ℝ, h = l}⟩

theorem ext_eq_abelianProd {X : Type} (C : LocalAlgebraicChart X) : C.ext Y = C.abelianProd (ratio_scalar_descends Y) := by
  unfold LocalAlgebraicChart.ext LocalAlgebraicChart.abelianProd ratio_scalar_descends
  congr 1
  ext h
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, ⟨l, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩

theorem mass_normalized_level_linear_chart [FiniteDimensional ℝ Y] {α : ℕ} (hα : 2 ≤ α) :
    AdmissibleFrame (ratio_scalar_descends Y) α (fun _ => ContinuousLinearMap.id ℝ Y) := by
  let B := Module.finBasis ℝ Y
  haveI := FiniteDimensional.proper_real Y
  refine ⟨⟨isOpen_univ, ?_⟩, fun _ _ => Function.bijective_id, ?_,
    ⟨fun y => ∑ i, co B i y * co B i y, .mono hα (chart_fn_finset_sum _ fun i =>
      ArithmeticCompatibleForms.mul (C := ratio_scalar_descends Y) (.gen ⟨co B i, rfl⟩) (.gen ⟨co B i, rfl⟩)),
      fun y _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _, fun R => ?_⟩, fun y _ ζ hζ => ?_⟩
  · rintro _ ⟨l, rfl⟩; exact l.contDiff.contDiffOn
  · rintro _ ⟨l, rfl⟩ v
    exact .congr (fun y _ => by rw [l.fderiv]; rfl) (.mono (Nat.zero_le _) (.const (l v)))
  · convert is_compact_sublevel_inter (isCompact_closedBall (0 : Y) (∑ i, (1 + R) * ‖B i‖))
      (f := fun y => ∑ i, co B i y * co B i y) (by fun_prop) R using 1
    ext y
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    rw [mem_closedBall_zero_iff, ← B.sum_repr y]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, ← coord_eq_repr]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : co B i y * co B i y ≤ R := le_trans (Finset.single_le_sum
      (f := fun i => co B i y * co B i y) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)) h.2
    rw [abs_le]; constructor <;> nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, B.repr ζ j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hζ (B.ext_elem fun i => by simpa using hc i)
    exact ⟨_, ⟨co B j, rfl⟩, by rw [(co B j).fderiv]; exact hj⟩

theorem mass_normalized_level_adjoin {C : LocalAlgebraicChart X} {α : ℕ} {ξ : X → X →L[ℝ] X} (r : X → ℂ) (h : AdmissibleFrame C α ξ)
    (hr : ContDiffOn ℝ 1 r C.U) (hf : ∀ e, IsPolyMap (C.adjoinComplex r) α (fun x => fderiv ℝ r x (ξ x e))) :
    AdmissibleFrame (C.adjoinComplex r) α ξ := by
  have up : ∀ {d f}, ArithmeticCompatibleForms C d f → ArithmeticCompatibleForms (C.adjoinComplex r) d f := fun hp =>
    mono18 (C := C) (C' := C.adjoinComplex r) (fun _ hx => hx) (fun _ hg => Or.inr (Or.inr hg)) hp
  obtain ⟨ρ, h1, h2⟩ := h.boundedCoannihilator
  have hl : ∀ (l : ℂ →L[ℝ] ℝ) v, ArithmeticCompatibleForms (C.adjoinComplex r) α fun x => fderiv ℝ (fun x => l (r x)) x (ξ x v) :=
    fun l v => .congr (fun x hx => DFunLike.congr_fun (l.hasFDerivAt.comp x
      ((hr.differentiableOn one_ne_zero).differentiableAt
        (h.smooth.1.mem_nhds hx)).hasFDerivAt).fderiv _) (hf v l)
  refine ⟨⟨h.smooth.1, ?_⟩, h.bij, ?_, ⟨ρ, up h1, h2⟩, fun x hx ζ hζ => ?_⟩
  · rintro g (rfl | rfl | hg)
    · exact Complex.reCLM.contDiff.comp_contDiffOn hr
    · exact Complex.imCLM.contDiff.comp_contDiffOn hr
    · exact h.smooth.2 g hg
  · rintro g (rfl | rfl | hg) v
    · exact hl Complex.reCLM v
    · exact hl Complex.imCLM v
    · exact up (h.frame g hg v)
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx ζ hζ
    exact ⟨f, Or.inr (Or.inr hf), hf'⟩

theorem mass_normalized_level_positive_part {C : LocalAlgebraicChart X} {α e : ℕ} {ξ : X → X →L[ℝ] X} {g : X → ℝ} (hC : IsCOneChart C) (hg : ArithmeticCompatibleForms C e g)
    (h : AdmissibleFrame (C.localize g) α ξ) : AdmissibleFrame ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.localize g).G⟩ α ξ := by
  have sub : {x | x ∈ C.U ∧ 0 < g x} ⊆ (C.localize g).U := fun x hx => ⟨hx.1, hx.2.ne'⟩
  have hRestrictToPositive : ∀ {d f}, ArithmeticCompatibleForms (C.localize g) d f → ArithmeticCompatibleForms ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.localize g).G⟩ d f := fun hp =>
    mono18 (C := C.localize g) (C' := ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.localize g).G⟩) sub (fun _ hf => hf) hp
  obtain ⟨ρ, h1, h2, h3⟩ := h.boundedCoannihilator
  refine ⟨⟨(cont_diff_on_of_chart_fn hC hg).continuousOn.isOpen_inter_preimage hC.1 (isOpen_Ioi (a := (0 : ℝ))),
    fun f hf => (h.smooth.2 f hf).mono sub⟩, fun x hx => h.bij x (sub hx),
    fun f hf v => hRestrictToPositive (h.frame f hf v), ⟨ρ, hRestrictToPositive h1, fun x hx => h2 x (sub hx), fun R => ?_⟩,
    fun x hx => h.sep x (sub hx)⟩
  convert is_compact_sublevel_inter (h3 R) (f := fun x => -g x) ((cont_diff_on_of_chart_fn hC hg).continuousOn.neg.mono
    fun x hx => hx.1.1) 0 using 1
  ext x
  exact ⟨fun a => ⟨⟨sub a.1, a.2⟩, neg_nonpos.2 a.1.2.le⟩,
    fun a => ⟨⟨a.1.1.1, lt_of_le_of_ne (neg_nonpos.1 a.2) a.1.1.2.symm⟩, a.1.2⟩⟩

theorem zero_count_bound_mono {C : LocalAlgebraicChart X} {b b' : ℕ → ℕ} (hb : ∀ M, b M ≤ b' M) (h : HasZeroCountBound C b) : HasZeroCountBound C b' :=
  fun M W _ _ _ hM V _ _ _ F hF Z hZ => (h M W hM V F hF Z hZ).trans (hb M)

end EffectiveZilberPink.K.FrameStability

namespace EffectiveZilberPink.K

open Set ChartCalculus AckermannDomination AdjointBasics FrameStability

theorem frame_stability_rules_proof : FrameStabilityRules := fun _ _ _ _ _ _ _ _ C _ ξ hα h =>
  ⟨fun _ g hg => ⟨mass_normalized_level_invert h hg, fun _ _ hc => argument_control_invert hc g (by omega)⟩,
    by rw [ext_eq_abelianProd C]; exact mass_normalized_level_prod h (mass_normalized_level_linear_chart hα),
    fun _ _ h' => ⟨mass_normalized_level_prod h h', fun _ _ hc => argument_control_prod_snd ξ h'.smooth hc⟩⟩

theorem chart_closure_rules_proof : ChartClosureRules := by
  refine ⟨fun X _ _ _ C α ξ => ⟨fun _ hα h => mass_normalized_level_mono h hα, mass_normalized_level_adjoin, fun _ _ => mass_normalized_level_positive_part⟩,
    fun U x hU hx hi hd X _ _ _ C b hC hb h => ?_, fun D n e hD hB => ⟨fun n' hn X _ _ _ C b hC hb h =>
      zero_count_bound_mono (fun M => hb (by omega)) (hB X C b hC hb h), fun r p hr hp hpr X _ _ _ C b hC hb h => ?_,
      fun g hg hg0 X _ _ _ C b hC hb h => ?_⟩⟩
  · refine zero_count_bound_mono (b := fun M => b (1 * M)) (fun M => hb (by omega))
      (zero_count_bound_of_local_diffeo (C := C.ext ℂ) (Prod.map id x) 1 le_rfl (smooth_ext hC) (hC.1.prod hU)
        (fun p hp => ⟨hp.1, mem_univ _⟩) (fun p hp q hq hpq =>
          Prod.ext (Prod.ext_iff.1 hpq).1 (hi hp.2 hq.2 (Prod.ext_iff.1 hpq).2)) (fun p hp => ?_) ?_
        (zero_count_bound_ext hC h))
    · have d1 := hx.differentiableAt (hU.mem_nhds hp.2)
      have := (hasFDerivAt_id p.1).prodMap p (d1.restrictScalars ℝ).hasFDerivAt
      refine ⟨this.differentiableAt, ?_⟩
      rw [this.fderiv]
      exact Function.bijective_id.prodMap (bijective_real_fderiv_of_deriv_ne_zero d1.hasDerivAt (hd _ hp.2))
    · rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl), rfl⟩)
      · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
  · have := zero_count_bound_adjoin_implicit_root (e := e) (smooth_prod hC hD) (fun q => r q.2) (fun q => p (q.1.2, q.2))
      (hr.comp contDiff_snd.contDiffOn fun q hq => hq.2) (fun l => by
        refine chart_fn_pullback (C := D.ext ℂ) (D := (C.abelianProd D).ext ℂ) (fun q => (q.1.2, q.2))
          (fun q hq => ⟨hq.1.2, mem_univ _⟩) ?_ (hp l)
        rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
        · exact Or.inl ⟨_, Or.inr ⟨g, hg, rfl⟩, rfl⟩
        · exact Or.inr ⟨l, rfl⟩)
      (fun q hq => by
        obtain ⟨h1, w, hw, h2⟩ := hpr _ hq.2
        exact ⟨h1, bijective_real_fderiv_of_deriv_ne_zero h2 hw⟩) (hB X C b hC hb h)
    refine zero_count_bound_mono (b := fun M => b (M + e + 2 + n)) (fun M => hb (by omega))
      (zero_count_bound_of_fewer_generators (C := (C.abelianProd D).adjoinComplex fun q => r q.2) (D := C.abelianProd (D.adjoinComplex r)) rfl ?_ this)
    rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl | hg), rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hg, rfl⟩))
  · have := zero_count_bound_invert (smooth_prod hC hD) (chart_fn_comp_snd hg) (hB X C b hC hb h)
    refine zero_count_bound_mono (b := fun M => b (M + e + 3 + n)) (fun M => hb (by omega))
      (zero_count_bound_of_fewer_generators (D := C.abelianProd ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩) ?_ ?_ this)
    · ext q
      exact ⟨fun hq => ⟨hq, hg0 _ hq.2⟩, fun hq => hq.1⟩
    · rintro _ (⟨f, hf, rfl⟩ | ⟨_, (rfl | hf), rfl⟩)
      · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, hf, rfl⟩)

end EffectiveZilberPink.K
