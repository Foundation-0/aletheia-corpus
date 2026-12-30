import GaussianModel.Foundations.Existence.Bundle.CauchyPompeiu
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.LocallyConvex.SeparatingDual

noncomputable section
namespace PCurvatureTheory
open Filter Topology MeasureTheory Metric Set GaussianFoundations.Existence.Dbar
open scoped ContDiff Convolution

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {f g : ℂ → V} {a b : ℂ → ℂ} {z : ℂ} {K U : Set ℂ}

def dbar (f : ℂ → V) (z : ℂ) : V := fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I

theorem dbar_congr (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := wirtingerDeriv_congr₂ h

@[simp] theorem dbar_const (v : V) : dbar (fun _ => v) z = 0 := wirtingerDeriv_const₂ v

theorem dbar_of_eventually {v : V} (h : ∀ᶠ t in 𝓝 z, f t = v) : dbar f z = 0 := (dbar_congr h).trans (dbar_const v)

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) : dbar (fun t => f t + g t) z = dbar f z + dbar g z :=
  wirtingerDeriv_add₂ hf hg

theorem dbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) : dbar (fun t => f t - g t) z = dbar f z - dbar g z := by
  simp [dbar, fderiv_fun_sub hf hg]; module

theorem dbar_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → V} (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dbar (fun t => ∑ i ∈ s, f i t) z = ∑ i ∈ s, dbar (f i) z := wirtingerDeriv_sum₂ h

theorem dbar_smul (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) :
    dbar (fun t => a t • f t) z = a z • dbar f z + dbar a z • f z := wirtingerDeriv_smul₂ ha hf

theorem dbar_mul (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    dbar (fun t => a t * b t) z = a z * dbar b z + dbar a z * b z := wirtingerDeriv_mul₂ ha hb

theorem differentiableAt_iff_dbar : DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dbar f z = 0 := holo_iff

theorem dbar_eq_zero (h : DifferentiableAt ℂ f z) : dbar f z = 0 := (holo_iff.1 h).2

theorem dbar_holo_smul (ha : DifferentiableAt ℂ a z) (hf : DifferentiableAt ℝ f z) : dbar (fun t => a t • f t) z = a z • dbar f z := by
  simp [dbar_smul (holo_iff.1 ha).1 hf, dbar_eq_zero ha]

theorem dbar_apply {E : ℂ → V →L[ℂ] W} (hE : DifferentiableAt ℂ E z) (hf : DifferentiableAt ℝ f z) :
    dbar (fun t => E t (f t)) z = E z (dbar f z) := by
  have h : fderiv ℝ (fun t => E t (f t)) z = _ :=
    (((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).hasFDerivAt.comp z (holo_iff.1 hE).1.hasFDerivAt).clm_apply hf.hasFDerivAt).fderiv
  have k := congr($(dbar_eq_zero hE) (f z))
  simp [dbar, h] at k ⊢
  linear_combination (norm := module) k

theorem dbar_map (L : V →L[ℂ] W) (hf : DifferentiableAt ℝ f z) : dbar (fun t => L (f t)) z = L (dbar f z) :=
  dbar_apply (differentiableAt_const L) hf

theorem contDiffAt_dbar (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dbar f) z := contDiffAt_wirtingerDeriv h

theorem contDiff_dbar (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dbar f) := contDiff_iff_contDiffAt.2 fun _ => contDiffAt_dbar h.contDiffAt

theorem contDiffOn_dbar (h : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) : ContDiffOn ℝ ∞ (dbar f) U :=
  fun _ m => (contDiffAt_dbar (h.contDiffAt (hU.mem_nhds m))).contDiffWithinAt

theorem tsupport_dbar : tsupport (dbar f) ⊆ tsupport f :=
  closure_minimal (Function.support_subset_iff'.2 fun _ m => dbar_of_eventually (notMem_tsupport_iff_eventuallyEq.1 m)) (isClosed_tsupport _)

theorem hasCompactSupport_dbar (h : HasCompactSupport f) : HasCompactSupport (dbar f) :=
  h.of_isClosed_subset (isClosed_tsupport _) tsupport_dbar

theorem contDiff_of_tsupport (h : ∀ z ∈ tsupport f, ContDiffAt ℝ ∞ f z) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.2 fun z => (em _).elim (h z) fun m => contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 m)

theorem contDiffAt_of_holo [CompleteSpace V] (h : DifferentiableOn ℂ f U) (hU : U ∈ 𝓝 z) : ContDiffAt ℝ ∞ f z :=
  (h.analyticAt hU).contDiffAt.restrict_scalars ℝ

theorem contDiffAt_holo_apply [CompleteSpace W] {E : ℂ → V →L[ℂ] W} (hE : DifferentiableOn ℂ E U) (hU : U ∈ 𝓝 z) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun t => E t (f t)) z :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.contDiffAt.comp z (contDiffAt_of_holo hE hU)).clm_apply hf

def cauchy (g : ℂ → V) (z : ℂ) : V := ∫ t : ℂ, ((mass : ℂ)⁻¹ * t⁻¹) • g (z - t)

theorem cauchy_eq (g : ℂ → V) (z : ℂ) : cauchy g z = (mass : ℂ)⁻¹ • ∫ t, (z - t)⁻¹ • g t := by
  rw [cauchy, ← integral_sub_left_eq_self _ _ z, ← integral_smul]; simp [mul_smul]

theorem locallyIntegrable_cauchy : LocallyIntegrable fun t : ℂ => (mass : ℂ)⁻¹ * t⁻¹ := locallyIntegrable_inv.smul (mass : ℂ)⁻¹

theorem integrable_cauchy (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) : Integrable fun t : ℂ => ((mass : ℂ)⁻¹ * t⁻¹) • g (z - t) :=
  hc.convolutionExists_right (.lsmul ℝ ℂ) locallyIntegrable_cauchy hg z

theorem cauchy_sub (hf : Continuous f) (cf : HasCompactSupport f) (hg : Continuous g) (cg : HasCompactSupport g) (z : ℂ) :
    cauchy (fun t => f t - g t) z = cauchy f z - cauchy g z := by
  simp only [cauchy, smul_sub, integral_sub (integrable_cauchy hf cf z) (integrable_cauchy hg cg z)]

theorem cauchy_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → V} (hg : ∀ i, Continuous (g i)) (hc : ∀ i, HasCompactSupport (g i)) (z : ℂ) :
    cauchy (fun t => ∑ i ∈ s, g i t) z = ∑ i ∈ s, cauchy (g i) z := by
  simp only [cauchy, Finset.smul_sum, integral_finsetSum s fun i _ => integrable_cauchy (hg i) (hc i) z]

theorem cauchy_smul (c : ℂ) (g : ℂ → V) (z : ℂ) : cauchy (fun t => c • g t) z = c • cauchy g z := by
  simp only [cauchy, ← integral_smul, smul_comm c]

theorem contDiff_cauchy (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ContDiff ℝ ∞ (cauchy g) :=
  hc.contDiff_convolution_right (.lsmul ℝ ℂ) locallyIntegrable_cauchy hg

def cauchyNorm (K : Set ℂ) : ℝ := mass⁻¹ * (volume.real K + ∫ t in closedBall (0 : ℂ) 1, ‖t⁻¹‖)

theorem cauchyNorm_nonneg (K : Set ℂ) : 0 ≤ cauchyNorm K := by have := mass_pos; unfold cauchyNorm; positivity

theorem norm_cauchy_le (hK : IsCompact K) {δ : ℝ} (h₀ : ∀ t ∉ K, g t = 0) (h : ∀ t, ‖g t‖ ≤ δ) (z : ℂ) : ‖cauchy g z‖ ≤ cauchyNorm K * δ := by
  have hδ := (norm_nonneg _).trans (h 0)
  have i : Integrable (K.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hK.measurableSet).2 (continuousOn_const.integrableOn_compact hK)
  have j : Integrable ((closedBall (0 : ℂ) 1).indicator fun t => ‖t⁻¹‖) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall ..)).norm
  rw [cauchy_eq, norm_smul, cauchyNorm, mul_assoc, norm_inv, Complex.norm_of_nonneg mass_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le ((i.add (j.comp_sub_left z)).mul_const δ) (.of_forall fun t => ?_)).trans_eq ?_)
    (inv_pos.2 mass_pos).le
  · have p : 0 ≤ (closedBall (0 : ℂ) 1).indicator (fun t => ‖t⁻¹‖) (z - t) := indicator_nonneg (by simp) _
    by_cases m : t ∈ K
    · grw [norm_smul, h, Pi.add_apply, indicator_of_mem m]; gcongr
      by_cases k : z - t ∈ closedBall 0 1
      · simp only [indicator_of_mem k]; simp
      · grw [← p]; simpa using inv_le_one_of_one_le₀ (le_of_lt (by simpa using k))
    · simpa [h₀ t m, m] using mul_nonneg p hδ
  · rw [integral_mul_const, integral_add' i (j.comp_sub_left z), integral_sub_left_eq_self, integral_indicator hK.measurableSet,
      integral_indicator measurableSet_closedBall]
    simp

variable [CompleteSpace V]

theorem cauchy_map [CompleteSpace W] (L : V →L[ℂ] W) (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    cauchy (fun t => L (g t)) z = L (cauchy g z) := by
  simp only [cauchy, ← L.integral_comp_comm (integrable_cauchy hg hc z), map_smul]

theorem cauchy_dbar (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : ℂ) : cauchy (dbar f) z = f z := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun L => ?_
  have h : ∫ t, (t - z)⁻¹ * dbar (fun t => L (f t)) t = _ :=
    pompeiu (A := univ) ⟨(L.restrictScalars ℝ).contDiff.comp hf, hc.comp_left L.map_zero, by simp⟩ z
  simp only [dbar_map L (hf.differentiable (by simp) _)] at h
  rw [← cauchy_map L (contDiff_dbar hf).continuous (hasCompactSupport_dbar hc), cauchy_eq]
  simp only [← neg_sub _ z, inv_neg, smul_eq_mul, neg_mul, integral_neg, h]
  simp [mass_pos.ne']

theorem dbar_cauchy (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) : dbar (cauchy g) z = g z := by
  have c := hg.continuous_fderiv (by simp)
  have e v : fderiv ℝ (cauchy g) z v = cauchy (fderiv ℝ g · v) z :=
    congr($((hc.hasFDerivAt_convolution_right (.lsmul ℝ ℂ) locallyIntegrable_cauchy (hg.of_le (by simp)) z).fderiv) v).trans
      (convolution_precompR_apply _ locallyIntegrable_cauchy (hc.fderiv ℝ) c z v)
  have i v := integrable_cauchy (c.clm_apply (continuous_const (y := v))) (hc.fderiv_apply ℝ v) z
  rw [← cauchy_dbar hg hc, dbar, e, e, cauchy, cauchy, ← integral_smul]
  refine (integral_add (i 1) ((i _).smul Complex.I)).symm.trans ?_
  simp only [cauchy, dbar, smul_add, Pi.smul_apply, smul_comm Complex.I]

theorem dbar_of_tendsto {F : ℕ → ℂ → V} (hU : U ∈ 𝓝 z) (hF : ∀ m, ContDiffOn ℝ ∞ (F m) U) (hg : ContDiffOn ℝ ∞ g U)
    (l : TendstoUniformlyOn F f atTop U) (l' : TendstoUniformlyOn (fun m => dbar (F m)) g atTop U) : ContDiffAt ℝ ∞ f z ∧ dbar f z = g z := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.1 hU
  have B := bump_cut z hr
  have half : ball z (r / 2) ⊆ ball z r := ball_subset_ball (by linarith)
  have s {u : ℂ → V} (hu : ContDiffOn ℝ ∞ u (ball z r)) : ContDiff ℝ ∞ fun t => cut z r t • u t := contDiff_of_tsupport fun t m =>
    B.1.contDiffAt.smul (hu.contDiffAt (isOpen_ball.mem_nhds (B.subset (tsupport_smul_subset_left _ _ m))))
  have c (u : ℂ → V) : HasCompactSupport fun t => cut z r t • u t := B.2.smul_right
  have sF m := s (contDiffOn_dbar ((hF m).mono sub) isOpen_ball)
  have sg := s (hg.mono sub)
  have lim : TendstoUniformlyOn (fun m => cauchy fun t => cut z r t • dbar (F m) t) (cauchy fun t => cut z r t • g t) atTop U := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε (cauchyNorm (tsupport (cut z r)))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 l' δ hδ] with m hm x _
    rw [dist_eq_norm, ← cauchy_sub sg.continuous (c _) (sF m).continuous (c _)]
    refine (norm_cauchy_le B.2 (fun t m => by simp [image_eq_zero_of_notMem_tsupport m]) (fun t => ?_) x).trans_lt lt
    by_cases k : t ∈ ball z r
    · have : ‖cut z r t‖ ≤ 1 := by simp [cut, abs_of_nonneg model.nonneg, model.le_one]
      grw [← smul_sub, norm_smul, this, one_mul, ← dist_eq_norm, hm t (sub k)]
    · simp [B.eq_zero k, hδ.le]
  have holo := (((l.sub lim).mono (half.trans sub)).tendstoLocallyUniformlyOn).differentiableOn (.of_forall fun m t k => by
    have d := (((hF m).mono sub).contDiffAt (isOpen_ball.mem_nhds (half k))).differentiableAt (by simp)
    have d' := (contDiff_cauchy (sF m) (c _)).differentiable (by simp) t
    refine (differentiableAt_iff_dbar.2 ⟨d.sub d', (dbar_sub d d').trans ?_⟩).differentiableWithinAt
    simp [dbar_cauchy (sF m) (c _), cut_eq_one k]) isOpen_ball
  have n := ball_mem_nhds z (half_pos hr)
  have t := (contDiff_cauchy sg (c _)).contDiffAt (x := z)
  have sf : ContDiffAt ℝ ∞ f z := by simpa using (contDiffAt_of_holo holo n).add t
  have := (dbar_sub (sf.differentiableAt (by simp)) (t.differentiableAt (by simp))).symm.trans (dbar_eq_zero (holo.differentiableAt n))
  exact ⟨sf, by simpa [dbar_cauchy sg (c _), cut_eq_one (mem_of_mem_nhds n), sub_eq_zero] using this⟩

end PCurvatureTheory
