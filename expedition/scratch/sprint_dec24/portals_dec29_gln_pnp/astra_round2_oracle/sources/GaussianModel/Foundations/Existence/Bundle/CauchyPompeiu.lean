import Mathlib

noncomputable section
namespace GaussianFoundations.Existence.Dbar
open Filter Topology Complex MeasureTheory Metric Set ComplexConjugate
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {a b : ℂ → ℂ} {c x z : ℂ} {A B : Set ℂ} {r : ℝ}

def wirtingerDeriv₂ (c : ℂ) (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z 1 + c • fderiv ℝ f z I

theorem wirtingerDeriv_congr₂ (h : f =ᶠ[𝓝 z] g) : wirtingerDeriv₂ c f z = wirtingerDeriv₂ c g z := by simp only [wirtingerDeriv₂, h.fderiv_eq]
@[simp] theorem wirtingerDeriv_const₂ (v : E) : wirtingerDeriv₂ c (fun _ => v) z = 0 := by simp [wirtingerDeriv₂]
@[simp] theorem wirtinger_sub_const : wirtingerDeriv₂ c (· - x) z = 1 + c * I := by simp [wirtingerDeriv₂, fderiv_sub_const]

theorem wirtingerDeriv_add₂ (h : DifferentiableAt ℝ f z) (k : DifferentiableAt ℝ g z) : wirtingerDeriv₂ c (fun t => f t + g t) z = wirtingerDeriv₂ c f z + wirtingerDeriv₂ c g z := by
  simp [wirtingerDeriv₂, fderiv_fun_add h k]; abel

theorem wirtingerDeriv_sum₂ {ι : Type*} {s : Finset ι} {f : ι → ℂ → E} (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDeriv₂ c (fun t => ∑ i ∈ s, f i t) z = ∑ i ∈ s, wirtingerDeriv₂ c (f i) z := by
  simp [wirtingerDeriv₂, fderiv_fun_sum h, Finset.sum_add_distrib, Finset.smul_sum]

theorem wirtingerDeriv_smul₂ (h : DifferentiableAt ℝ a z) (k : DifferentiableAt ℝ f z) : wirtingerDeriv₂ c (fun t => a t • f t) z = a z • wirtingerDeriv₂ c f z + wirtingerDeriv₂ c a z • f z := by
  simp [wirtingerDeriv₂, fderiv_fun_smul h k]; module

theorem wirtingerDeriv_mul₂ (h : DifferentiableAt ℝ a z) (k : DifferentiableAt ℝ b z) : wirtingerDeriv₂ c (fun t => a t * b t) z = a z * wirtingerDeriv₂ c b z + wirtingerDeriv₂ c a z * b z :=
  wirtingerDeriv_smul₂ h k

theorem holo_iff : DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ wirtingerDeriv₂ I f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, wirtingerDeriv₂, ← smul_eq_zero_iff_right I_ne_zero]
  simp [-smul_eq_zero, smul_smul, ← sub_eq_add_neg, sub_eq_zero, eq_comm (a := fderiv ℝ f z I)]

theorem wirtingerDeriv_comp (h : DifferentiableAt ℝ f (a z)) (k : HasDerivAt a c z) : wirtingerDeriv₂ I (f ∘ a) z = conj c • wirtingerDeriv₂ I f (a z) := by
  have e (L : ℂ →L[ℝ] E) (w : ℂ) : L w = (w.re : ℂ) • L 1 + (w.im : ℂ) • L I := by
    rw [coe_smul, coe_smul, ← map_smul, ← map_smul, ← map_add]; simp
  have c' : conj c = c.re - c.im * I := by simp [Complex.ext_iff]
  simp only [wirtingerDeriv₂, (h.hasFDerivAt.comp z (k.hasFDerivAt.restrictScalars ℝ)).fderiv, ContinuousLinearMap.comp_apply]
  rw [e, e _ (ContinuousLinearMap.restrictScalars ℝ _ I), c']
  match_scalars <;> simp [Complex.ext_iff]

theorem contDiffAt_wirtingerDeriv (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (wirtingerDeriv₂ c f) z :=
  have := h.fderiv_right (m := ∞) le_rfl
  (this.clm_apply contDiffAt_const).add ((this.clm_apply contDiffAt_const).const_smul c)

theorem wirtinger_comm₂ (h : ContDiffAt ℝ ∞ f z) (c d : ℂ) : wirtingerDeriv₂ c (wirtingerDeriv₂ d f) z = wirtingerDeriv₂ d (wirtingerDeriv₂ c f) z := by
  have k v := ((h.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have e c : fderiv ℝ (wirtingerDeriv₂ c f) z = _ := ((k 1).add ((k I).const_smul c)).fderiv
  rw [wirtingerDeriv₂, wirtingerDeriv₂, e, e]
  simp [(h.of_le (m := 2) (by decide)).isSymmSndFDerivAt (by simp) I 1]; module

structure Bump (A : Set ℂ) (a : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  zero {z : ℂ} : z ∉ A → a =ᶠ[𝓝 z] 0

namespace Bump
variable (h : Bump A a)
include h

theorem diff : DifferentiableAt ℝ a z := h.smooth.differentiable (by simp) z
theorem eq_zero (m : z ∉ A) : a z = 0 := (h.zero m).self_of_nhds
theorem subset : tsupport a ⊆ A := fun _ m => not_not.1 fun k => notMem_tsupport_iff_eventuallyEq.2 (h.zero k) m
theorem mono (l : A ⊆ B) : Bump B a := ⟨h.1, h.2, fun m => h.zero (mt (@l _) m)⟩
theorem integrable : Integrable a := h.1.continuous.integrable_of_hasCompactSupport h.2

theorem mul (k : ∀ z ∈ A, ContDiffAt ℝ ∞ b z) : Bump A fun t => b t * a t := by
  have e {z} (m : z ∉ A) : (fun t => b t * a t) =ᶠ[𝓝 z] 0 := (h.zero m).mono (by simp +contextual)
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h.2.mul_left, e⟩
  by_cases m : z ∈ A
  exacts [(k z m).mul h.1.contDiffAt, contDiffAt_const.congr_of_eventuallyEq (e m)]

protected theorem bump_wirtingerDeriv (c : ℂ) : Bump A (wirtingerDeriv₂ c a) :=
  ⟨contDiff_iff_contDiffAt.2 fun _ => contDiffAt_wirtingerDeriv h.1.contDiffAt, (h.2.fderiv_apply ℝ 1).add (h.2.fderiv_apply ℝ I).mul_left,
    fun m => (h.zero m).eventuallyEq_nhds.mono fun _ e => (wirtingerDeriv_congr₂ e).trans (wirtingerDeriv_const₂ 0)⟩

theorem integral_wirtinger₂ (c : ℂ) : ∫ t, wirtingerDeriv₂ c a t = 0 := by
  have i v : Integrable (fderiv ℝ a · v) :=
    ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport (h.2.fderiv_apply ℝ v)
  have e v : ∫ t, fderiv ℝ a t v = 0 := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ => 1) (g := a) (v := v) (by simp) (by simpa using i v)
      (by simpa using h.integrable) (by simp) fun _ _ => h.diff
  simp [wirtingerDeriv₂, integral_add (i 1) ((i I).const_mul c), integral_const_mul, e]

theorem parts (k : ContDiff ℝ ∞ b) : ∫ t, b t * wirtingerDeriv₂ c a t = -∫ t, wirtingerDeriv₂ c b t * a t := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add ((h.bump_wirtingerDeriv c).mul fun _ _ => k.contDiffAt).integrable (h.mul fun _ _ => contDiffAt_wirtingerDeriv k.contDiffAt).integrable]
  simpa only [wirtingerDeriv_mul₂ (k.differentiable (by simp) _) h.diff] using (h.mul fun _ _ => k.contDiffAt).integral_wirtinger₂ c

end Bump

def model : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

def cut (x : ℂ) (r : ℝ) (t : ℂ) : ℂ := model ((t - x) / r)

theorem cut_eq_one (m : z ∈ ball x (r / 2)) : cut x r z = 1 := by
  have p : 0 < r := by linarith [pos_of_mem_ball m]
  rw [mem_ball_iff_norm] at m
  refine ofReal_eq_one.2 (model.one_of_mem_closedBall ?_)
  simp [model, abs_of_pos p, div_le_iff₀ p]; linarith

theorem wirtinger_cutoff_eq_zero (m : z ∈ ball x (r / 2)) : wirtingerDeriv₂ c (cut x r) z = 0 :=
  (wirtingerDeriv_congr₂ ((isOpen_ball.eventually_mem m).mono fun _ => cut_eq_one)).trans (wirtingerDeriv_const₂ 1)

theorem bump_cut (x : ℂ) (p : 0 < r) : Bump (ball x r) (cut x r) := by
  have s : tsupport (cut x r) ⊆ closedBall x (3 / 4 * r) := closure_minimal (Function.support_subset_iff'.2 fun t m => ofReal_eq_zero.2 <|
    model.zero_of_le_dist (by simpa [model, abs_of_pos p, le_div_iff₀ p, dist_eq_norm] using (not_le.1 (mt mem_closedBall.2 m)).le)) isClosed_closedBall
  exact ⟨ofRealCLM.contDiff.comp (model.contDiff.comp (by fun_prop)), (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) s,
    fun m => notMem_tsupport_iff_eventuallyEq.1 fun k => m (closedBall_subset_ball (by linarith) (s k))⟩

theorem bump_wirtinger_cutoff (x : ℂ) (p : 0 < r) : Bump (ball x r \ ball x (r / 2)) (wirtingerDeriv₂ c (cut x r)) :=
  have h := (bump_cut x p).bump_wirtingerDeriv c
  ⟨h.1, h.2, fun m => (not_and_or.1 m).elim h.zero fun m => (isOpen_ball.eventually_mem (not_not.1 m)).mono fun _ => wirtinger_cutoff_eq_zero⟩

theorem norm_wirtinger_cutoff_le : ∃ C, ∀ x t, ∀ r > 0, ‖wirtingerDeriv₂ I (cut x r) t‖ ≤ C / r := by
  have h := bump_cut 0 one_pos
  obtain ⟨C, b⟩ := (h.bump_wirtingerDeriv I).1.continuous.bounded_above_of_compact_support (h.bump_wirtingerDeriv I).2
  refine ⟨C, fun x t r p => ?_⟩
  rw [show cut x r = cut 0 1 ∘ fun t => (t - x) / r by ext; simp [cut], wirtingerDeriv_comp h.diff (((hasDerivAt_id' t).sub_const x).div_const _)]
  grw [norm_smul, b]; simp [abs_of_pos p, inv_mul_eq_div]

def mass : ℝ := ∫ t : ℂ, 2 / (1 + ‖t‖ ^ 2) ^ 2

theorem integrable_mass : Integrable fun t : ℂ => 2 / (1 + ‖t‖ ^ 2) ^ 2 := by
  convert (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4) (by norm_num)).const_mul 2 using 2 with t
  norm_num [div_eq_mul_inv]

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop (disch := intros; positivity)) integrable_mass (fun _ => by positivity) (by simp)

theorem locallyIntegrable_inv : LocallyIntegrable fun t : ℂ => t⁻¹ :=
  locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) (.of_forall (by simp [Real.rpow_neg_one])) (by fun_prop)

theorem pompeiu_zero (h : Bump A a) : ∫ t, t⁻¹ * wirtingerDeriv₂ I a t = -(mass * a 0) := by
  let k (ε : ℝ) (t : ℂ) := conj t * (ε ^ 2 + t * conj t)⁻¹
  have n (ε : ℝ) (t : ℂ) : ε ^ 2 + t * conj t = (ε ^ 2 + ‖t‖ ^ 2 : ℝ) := by simp [mul_conj']
  have e (ε : ℝ) (p : 0 < ε) : ∫ t, k ε t * wirtingerDeriv₂ I a t = -∫ t : ℂ, (2 / (1 + ‖t‖ ^ 2) ^ 2) • a (ε • t) := by
    have z (t : ℂ) : ε ^ 2 + t * conj t ≠ 0 := by rw [n, ofReal_ne_zero]; positivity
    have s : ContDiff ℝ ∞ (k ε) := conjCLE.contDiff.mul ((contDiff_const.add (contDiff_id.mul conjCLE.contDiff)).inv z)
    have w (t : ℂ) : wirtingerDeriv₂ I (k ε) t = 2 * ε ^ 2 / (ε ^ 2 + t * conj t) ^ 2 := by
      have j := conjCLE.hasFDerivAt (x := t)
      have : fderiv ℝ (k ε) t = _ := (j.mul ((hasDerivAt_inv (z t)).comp_hasFDerivAt t (((hasFDerivAt_id t).mul j).const_add _))).fderiv
      have z := z t
      simp [wirtingerDeriv₂, this]; field_simp; ring_nf; simp; ring
    rw [h.parts s, neg_inj, ← smul_right_inj (inv_pos.2 (pow_pos p 2)).ne']
    refine Eq.trans (by simp) ((Measure.integral_comp_smul volume (fun t => wirtingerDeriv₂ I (k ε) t * a t) ε).symm.trans ?_)
    rw [← integral_smul]; congr 1; ext t
    rw [w, n, norm_smul, Real.norm_of_nonneg p.le]
    have := ofReal_ne_zero.2 p.ne'
    simp; field_simp
  have d := h.bump_wirtingerDeriv I
  have c := h.1.continuous; have c' := d.1.continuous
  obtain ⟨C, b⟩ := c.bounded_above_of_compact_support h.2
  have l : ContinuousAt (fun ε => ∫ t, k ε t * wirtingerDeriv₂ I a t) 0 := by
    refine continuousAt_of_dominated (.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ε => ?_)
      (locallyIntegrable_inv.integrable_smul_right_of_hasCompactSupport c' d.2).norm ?_ <;> filter_upwards [volume.ae_ne (0 : ℂ)] with t z
    · simp only [k, n, norm_mul, norm_smul, norm_inv, norm_real, norm_conj]
      gcongr; rw [Real.norm_of_nonneg (by positivity)]; field_simp; nlinarith
    · fun_prop (disch := simpa)
  have m : Continuous fun ε : ℝ => ∫ t : ℂ, (2 / (1 + ‖t‖ ^ 2) ^ 2) • a (ε • t) :=
    continuous_of_dominated (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) (fun ε => .of_forall fun t => by grw [norm_smul, b])
      (integrable_mass.norm.mul_const C) (.of_forall fun _ => by fun_prop)
  have := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] 0) l.continuousWithinAt m.neg.continuousWithinAt (eventually_nhdsWithin_of_forall e)
  have k0 t : k 0 t = t⁻¹ := by by_cases z : t = 0 <;> simp [k, z]
  simpa only [k0, Pi.neg_apply, zero_smul, integral_smul_const, ← real_smul, mass] using this

theorem pompeiu (h : Bump A a) (x : ℂ) : ∫ t, (t - x)⁻¹ * wirtingerDeriv₂ I a t = -(mass * a x) := by
  rw [← integral_add_right_eq_self _ x]
  simpa [wirtingerDeriv₂, fderiv_comp_add_right] using pompeiu_zero (A := univ) (a := fun t => a (t + x))
    ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph (.addRight x), by simp⟩

end GaussianFoundations.Existence.Dbar
