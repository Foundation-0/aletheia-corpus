/- Reading edition
Builds a smooth bijective parametrisation of the strip |Re z| < 1, Im z > 3/4, together
with a generator list from E2, Δ and related modular functions. The j-invariant is shown
polynomial of degree four.
-/

import Mathlib
import P.AdditionalResults.F.FrameStabilityClosureProofs
import P.AdditionalResults.S.StripParametrizationByReals

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K.StripCoordinates

open Metric Set Module ChartCalculus AckermannDomination AdjointBasics FrameStability

theorem coord_properties (t : ℝ) : coord9 t ^ 2 < 1 ∧ t = coord9 t * (1 - coord9 t * coord9 t)⁻¹ ∧
    HasDerivAt coord9 ((1 - coord9 t * coord9 t) * (1 - coord9 t * coord9 t) * (1 + coord9 t * coord9 t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have hDeriv28 := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold coord9
  refine ⟨?_, ?_, hDeriv28.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem scaled_profile_properties (u : ℝ) : 0 < scaledProfile u ∧ u = scaledProfile u + (-1) * (scaledProfile u)⁻¹ ∧
    HasDerivAt scaledProfile (scaledProfile u * scaledProfile u * (1 + scaledProfile u * scaledProfile u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have hDeriv28 := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold scaledProfile
  refine ⟨?_, ?_, hDeriv28.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem strip_param_re (t u : ℝ) : (stripParam t u).re = coord9 t := by simp [stripParam]
theorem strip_param_im (t u : ℝ) : (stripParam t u).im = 3 / 4 + scaledProfile u := by simp [stripParam]

theorem strip_param_mem_strip (t u : ℝ) : |(stripParam t u).re| < 1 ∧ 3 / 4 < (stripParam t u).im := by
  rw [strip_param_re, strip_param_im]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (coord_properties t).1, by linarith [(scaled_profile_properties u).1]⟩

theorem cont_diff_strip_param (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => stripParam p.1 p.2) := by
  have h1 : ContDiff ℝ k coord9 := by
    unfold coord9
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k scaledProfile := by
    unfold scaledProfile
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold stripParam
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem range_strip_param : range (fun p : ℝ × ℝ => stripParam p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact strip_param_mem_strip _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (stripParam _ _).re = _
    rw [strip_param_re, coord9, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (stripParam _ _).im = _
    rw [strip_param_im, scaledProfile]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def generatorList : List (ℂ → ℂ) := [id, hParam3, eisensteinFour, eisensteinSix, fun z => (hBSize z)⁻¹]
noncomputable def reDecay (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def imDecay (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def FiniteGrowthAlgebra : List (ℂ → ℝ) :=
  reDecay :: imDecay :: (generatorList.map (fun f z => (f z).re) ++ generatorList.map (fun f z => (f z).im))

theorem mem_generator_list_iff {h : ℂ → ℝ} : h ∈ FiniteGrowthAlgebra ↔ h = reDecay ∨ h = imDecay ∨ (∃ f ∈ generatorList, (fun z => (f z).re) = h) ∨
    ∃ f ∈ generatorList, (fun z => (f z).im) = h := by
  simp only [FiniteGrowthAlgebra, List.mem_cons, List.mem_append, List.mem_map]

theorem mem_basic_function_list_iff {f : ℂ → ℂ} : f ∈ generatorList ↔ f = id ∨ f = hParam3 ∨ f = eisensteinFour ∨ f = eisensteinSix ∨ f = fun z => (hBSize z)⁻¹ := by
  simp only [generatorList, List.mem_cons, List.not_mem_nil, or_false]

theorem isOpen_upperHalf : IsOpen ModularUnlikelyIntersections.upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem hasDerivAt_inv2 (hJCastNonneg : ModularDifferentialIdentities) {z : ℂ} (hz : z ∈ ModularUnlikelyIntersections.upperHalf) :
    HasDerivAt (fun z => (hBSize z)⁻¹) (-twoPiI * (hParam3 z * (hBSize z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := hJCastNonneg.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_upperHalf.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, taggedConsistencyRows]; push_cast; field_simp
  · show (hBSize w)⁻¹ = (widthBound w ^ 6)⁻¹
    rw [(hJCastNonneg.1 w hw).2.1]

theorem cont_diff_on_basic_function (hJCastNonneg : ModularDifferentialIdentities) {f : ℂ → ℂ} (hf : f ∈ generatorList) (k : ℕ) : ContDiffOn ℝ k f ModularUnlikelyIntersections.upperHalf := by
  have : DifferentiableOn ℂ f ModularUnlikelyIntersections.upperHalf := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := hJCastNonneg.1 z hz
    rcases mem_basic_function_list_iff.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (hasDerivAt_inv2 hJCastNonneg hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn isOpen_upperHalf).restrict_scalars ℝ

theorem cont_diff_on_generator (hJCastNonneg : ModularDifferentialIdentities) {h : ℂ → ℝ} (hh : h ∈ FiniteGrowthAlgebra) (k : ℕ) : ContDiffOn ℝ k h ModularUnlikelyIntersections.upperHalf := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases mem_generator_list_iff.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (cont_diff_on_basic_function hJCastNonneg hf k)
  · exact c2.comp_contDiffOn (cont_diff_on_basic_function hJCastNonneg hf k)

def upperHalfFrame : LocalAlgebraicChart ℂ := ⟨ModularUnlikelyIntersections.upperHalf, {h | h ∈ FiniteGrowthAlgebra}⟩

theorem poly_map_basic_function {f : ℂ → ℂ} (hf : f ∈ generatorList) : IsPolyMap upperHalfFrame 1 f :=
  (poly_map_complex_iff_re_im _ _).2 ⟨.gen (mem_generator_list_iff.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (mem_generator_list_iff.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem mul5 {d e : ℕ} {f g : ℂ → ℂ} (hf : IsPolyMap upperHalfFrame d f) (hg : IsPolyMap upperHalfFrame e g) :
    IsPolyMap upperHalfFrame (d + e) (fun z => f z * g z) := (adjoint_pairs_proof ℂ upperHalfFrame).2.2.2.2.2.2 d e f g hf hg

theorem map_cast_comm {f g h : ℂ → ℂ} (hf : IsPolyMap upperHalfFrame 2 f) (hg : IsPolyMap upperHalfFrame 2 g) (a b : ℂ)
    (e : ∀ z ∈ ModularUnlikelyIntersections.upperHalf, h z = a * f z + b * g z) : IsPolyMap upperHalfFrame 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (mul5 (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (mul5 (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem poly_map_fderiv_basic_function (hJCastNonneg : ModularDifferentialIdentities) {f : ℂ → ℂ} (hf : f ∈ generatorList) (e : ℂ) : IsPolyMap upperHalfFrame 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inr (Or.inl rfl)))
  have Q := poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases mem_basic_function_list_iff.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact map_cast_comm (mul5 P P) (poly_map_mono_degree Q (by omega)) (e * twoPiI / 12) (-(e * twoPiI / 12)) fun z hz => by
      rw [fd (hJCastNonneg.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact map_cast_comm (mul5 P Q) (poly_map_mono_degree R (by omega)) (e * twoPiI / 3) (-(e * twoPiI / 3)) fun z hz => by
      rw [fd (hJCastNonneg.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact map_cast_comm (mul5 P R) (mul5 Q Q) (e * twoPiI / 2) (-(e * twoPiI / 2)) fun z hz => by
      rw [fd (hJCastNonneg.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact map_cast_comm (mul5 P I) (mul5 P I) (-(e * twoPiI)) 0 fun z hz => by rw [fd (hasDerivAt_inv2 hJCastNonneg hz)]; ring

theorem pre : ArithmeticCompatibleForms upperHalfFrame 1 (fun z => z.re) := ((poly_map_complex_iff_re_im _ _).1 (poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inl rfl)))).1
theorem chart_fn_im_shift : ArithmeticCompatibleForms upperHalfFrame 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((poly_map_complex_iff_re_im _ _).1 (poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem chart_fn_re_weight : ArithmeticCompatibleForms upperHalfFrame 1 reDecay := .gen (mem_generator_list_iff.2 (Or.inl rfl))
theorem chart_fn_im_weight : ArithmeticCompatibleForms upperHalfFrame 1 imDecay := .gen (mem_generator_list_iff.2 (Or.inr (Or.inl rfl)))

theorem chart_fn_fderiv_generator (hJCastNonneg : ModularDifferentialIdentities) {h : ℂ → ℝ} (hh : h ∈ FiniteGrowthAlgebra) (e : ℂ) : ArithmeticCompatibleForms upperHalfFrame 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have hDenomNe : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv hDenomNe).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ generatorList, ∀ l : ℂ →L[ℝ] ℝ, ArithmeticCompatibleForms upperHalfFrame 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((cont_diff_on_basic_function hJCastNonneg hf 1).differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalf.mem_nhds hz)).hasFDerivAt).fderiv _) (poly_map_fderiv_basic_function hJCastNonneg hf e l)
  rcases mem_generator_list_iff.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (chart_fn_const_mul (.mul (.mul pre chart_fn_re_weight) chart_fn_re_weight) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (chart_fn_const_mul (.mul (.mul chart_fn_im_shift chart_fn_im_weight) chart_fn_im_weight) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem poly_map_j_invariant (hJCastNonneg : ModularDifferentialIdentities) : IsPolyMap upperHalfFrame 4 ModularUnlikelyIntersections.jComplex := by
  have Q := poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := poly_map_basic_function (mem_basic_function_list_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (mul5 (mul5 (mul5 Q Q) Q) I l)
  obtain ⟨a1, a2, -, hAEq, -⟩ := hJCastNonneg.1 z hz
  rw [hAEq, ← a2, complex_rho_grade_two_blocks]; field_simp

end EffectiveZilberPink.K.StripCoordinates
