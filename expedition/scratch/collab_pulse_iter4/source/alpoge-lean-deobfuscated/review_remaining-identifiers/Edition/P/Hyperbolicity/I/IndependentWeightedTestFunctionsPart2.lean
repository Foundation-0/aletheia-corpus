/- Reading edition
Combines local bounds on period graph weights, disjointly supported test functions and
weighted orthogonality to construct linearly independent families.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private lemma aemeasurable_of_upperSemicontinuousOn {s : Set (ComplexVec n)} {f : ComplexVec n → ℝ} (hs : IsOpen s)
    (hf : UpperSemicontinuousOn f s) : AEMeasurable f (volume.restrict s) := by
  classical
  have hopen : ∀ a : ℝ, IsOpen {x | x ∈ s ∧ f x < a} := by
    intro a
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxa⟩
    have h1 : ∀ᶠ x' in 𝓝[s] x, f x' < a := hf x hx a hxa
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at h1
    filter_upwards [h1, hs.mem_nhds hx] with x' h1 h2 using ⟨h2, h1⟩
  have hm : Measurable (s.piecewise f 0) := by
    refine measurable_of_Iio fun a => ?_
    have : s.piecewise f 0 ⁻¹' Iio a = {x | x ∈ s ∧ f x < a} ∪ (sᶜ ∩ {_x | (0 : ℝ) < a}) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact (hopen a).measurableSet.union (hs.measurableSet.compl.inter (MeasurableSet.const _))
  refine hm.aemeasurable.congr ?_
  exact (ae_restrict_iff' hs.measurableSet).mpr (Eventually.of_forall fun x hx => by simp [Set.piecewise, hx])

private lemma contDiff_log_one_add_sq_norm : ContDiff ℝ ∞ (fun ξ : ComplexVec n => Real.log (1 + normSq2 ξ)) := by
  have h : ContDiff ℝ ∞ (fun ξ : ComplexVec n => normSq2 ξ) := by
    unfold normSq2
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  refine (contDiff_const.add h).log fun ξ => ?_
  have : 0 ≤ normSq2 ξ := Finset.sum_nonneg fun i _ => by positivity
  linarith

private lemma levi_form_const_mul2 {f : ComplexVec n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (y v : ComplexVec n) :
    leviForm2 (fun x => c * f x) y v = c * leviForm2 f y v := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hDiffFderiv : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun x => c * f x) = fun x => c • fderiv ℝ f x :=
    funext fun x => fderiv_const_smul (hd x) c
  have h2 : fderiv ℝ (fun x => c • fderiv ℝ f x) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (hDiffFderiv y) c
  unfold leviForm2
  rw [h1, h2]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma graph_weight_condition_pos_mul {Z : PeriodRepresentation n} {w : ComplexVec n × ℂ → ℝ} (hL : mongeAmpereLeviBounds)
    (hw : Z.hasLocalMongeAmpereBound w) {m : ℝ} (hm : 0 < m) : Z.isViscosityPshOnBranches (fun p => m * w p) := by
  intro U t hU
  obtain ⟨hW, hLocalBound29⟩ := hw U t hU
  refine ⟨⟨fun x hx y hy => ?_, fun y hy => ?_⟩, fun y hy ψ hψ hmax v => ?_⟩
  · have hlt : w (x, t x) < y / m := by rw [lt_div_iff₀ hm]; linarith
    filter_upwards [hW.1 x hx (y / m) hlt] with x' hx'
    have := (lt_div_iff₀ hm).mp hx'
    linarith
  · obtain ⟨b, hb⟩ := hW.2 y hy
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm.le⟩
  · obtain ⟨r, hr, c, hc, hT⟩ := hLocalBound29 y hy
    have hψ' : ContDiff ℝ ∞ (fun x => m⁻¹ * ψ x) := contDiff_const.mul hψ
    have hLocalMax : IsLocalMax ((fun ξ => w (ξ, t ξ)) - fun x => m⁻¹ * ψ x) y := by
      filter_upwards [hmax] with z hz
      simp only [Pi.sub_apply] at hz ⊢
      have e : ∀ x, w (x, t x) - m⁻¹ * ψ x = m⁻¹ * (m * w (x, t x) - ψ x) := fun x => by
        field_simp
      rw [e, e]
      exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hm.le)
    have hD := hT y (mem_ball_self hr) _ hψ' hLocalMax
    have h2 : ContDiffAt ℝ 2 (fun x => m⁻¹ * ψ x) y := (hψ'.of_le (by simp)).contDiffAt
    have h0 := ((hL n _ y c hc h2 hD).1 v).1
    rw [levi_form_const_mul2 hψ] at h0
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hm)).mp h0

private lemma exists_ball_with_graph_weight_bounds {Z : PeriodRepresentation n} {w : ComplexVec n × ℂ → ℝ} (hw : Z.hasLocalMongeAmpereBound w)
    {U : Set (ComplexVec n)} {t : ComplexVec n → ℂ} (hU : Z.IsLocalSection U t) {y : ComplexVec n} (hy : y ∈ U) :
    ∃ r > 0, ∃ b c : ℝ, 0 < c ∧ closedBall y r ⊆ U ∧ IsExpBounded2 (ball y r) (fun ξ => w (ξ, t ξ)) ∧
      (∀ ξ ∈ ball y r, |w (ξ, t ξ)| ≤ b) ∧ isViscosityMongeAmpereBound (ball y r) c (fun ξ => w (ξ, t ξ)) := by
  obtain ⟨hW, hLocalBound29⟩ := hw U t hU
  obtain ⟨r₁, hr₁, c, hc, hT⟩ := hLocalBound29 y hy
  obtain ⟨b, hb⟩ := hW.2 y hy
  have hEventuallyLt : ∀ᶠ z in 𝓝 y, w (z, t z) < w (y, t y) + 1 := by
    have := hW.1 y hy (w (y, t y) + 1) (by linarith)
    rwa [nhdsWithin_eq_nhds.mpr (hU.1.mem_nhds hy)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hb.and (hEventuallyLt.and (hU.1.mem_nhds hy)))
  set r := min ε r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₁; linarith
  have hrLe : r ≤ r₁ := by have := min_le_right ε r₁; linarith
  have hsub : closedBall y r ⊆ ball y ε := closedBall_subset_ball hrε
  have hBallSub : ball y r ⊆ U := fun z hz => (hball (hsub (ball_subset_closedBall hz))).2.2
  refine ⟨r, hr0, max |b| (|w (y, t y)| + 1), c, hc, fun z hz => (hball (hsub hz)).2.2,
    ⟨hW.1.mono hBallSub, fun z hz => hW.2 z (hBallSub hz)⟩, fun ξ hξ => ?_,
    fun z hz ψ hψ hmax => hT z (ball_subset_ball hrLe hz) ψ hψ hmax⟩
  obtain ⟨h1, h2, -⟩ := hball (hsub (ball_subset_closedBall hξ))
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_abs_le b
    have := le_max_left |b| (|w (y, t y)| + 1)
    linarith
  · have := le_abs_self (w (y, t y))
    have := le_max_right |b| (|w (y, t y)| + 1)
    linarith

private lemma exists_nonempty_period_chart (hS : RootMonodromy) (Z : PeriodRepresentation n) :
    ∃ (U : Set (ComplexVec n)) (t : ComplexVec n → ℂ) (y : ComplexVec n), Z.IsLocalSection U t ∧ y ∈ U := by
  obtain ⟨⟨p, hp⟩, -, hEventually46⟩ := hS n 0 0 Z (fun i => i.elim0)
  obtain ⟨a, ha⟩ := hEventually46.exists
  obtain ⟨-, -, t, ht, -⟩ := ha p hp
  refine ⟨_, t, p.1, ht, mem_ball_self ?_⟩
  have h1 : 0 < ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ := norm_pos_iff.mpr hp.2
  have h2 : 0 < 2 + normSq2 p.1 := by
    have : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun i _ => by positivity
    linarith
  unfold PeriodRepresentation.scaledEvalPower
  positivity

private lemma exists_independent_of_escape_span2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (k : ℕ)
    (h : ∀ d < k, ∀ b : Fin d → V, (∀ j, b j ∈ S) → ∃ s ∈ S, s ∉ Submodule.span ℂ (range b)) :
    ∃ v : Fin k → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℂ v := by
  obtain ⟨b, hbSub, hSpan, hli⟩ := exists_linearIndependent ℂ S
  suffices he : Nonempty (Fin k ↪ b) by
    obtain ⟨e⟩ := he
    exact ⟨fun i => (e i : V), fun i => hbSub (e i).2, hli.comp e e.injective⟩
  by_contra hNonzero
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := Set.infinite_coe_iff.mpr hinf
    exact hNonzero ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
  have := hfin.fintype
  have hlt : Fintype.card b < k := by
    by_contra hle
    exact hNonzero ⟨(Fin.castLEEmb (not_lt.mp hle)).trans (Fintype.equivFin b).symm.toEmbedding⟩
  obtain ⟨s, hs, hns⟩ := h _ hlt (fun j => ((Fintype.equivFin b).symm j : V)) (fun j => hbSub (Subtype.prop _))
  apply hns
  have hr : range (fun j => ((Fintype.equivFin b).symm j : V)) = b := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact Subtype.prop _
    · intro hx
      exact ⟨Fintype.equivFin b ⟨x, hx⟩, by simp⟩
  rw [hr, hSpan]
  exact Submodule.subset_span hs

private lemma exists_nonzero_left_kernel_of_lt {d k : ℕ} (hdk : d < k) (A : Fin k → Fin d → ℂ) :
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ j, ∑ i, c i * A i j = 0 := by
  let f : (Fin k → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c j => ∑ i, c i * A i j
      map_add' := fun c c' => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hKerNeBot : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hdk)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  exact ⟨c, hc0, fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

private lemma lintegral_sq_le_sub_of_orthogonal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g r : X → ℂ} {K : ℝ} (hg : AEStronglyMeasurable g μ)
    (hr : AEStronglyMeasurable r μ) (hGBound12 : ∀ᵐ x ∂μ, ‖g x‖ ≤ K) (hrBound : ∀ᵐ x ∂μ, ‖r x‖ ≤ K)
    (h0 : ∫ x, g x * starRingEnd ℂ (r x) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x - r x‖ ^ 2) ∂μ := by
  have hK : ∀ᵐ x ∂μ, ‖g x‖ ≤ K ∧ ‖r x‖ ≤ K := hGBound12.and hrBound
  have hgSqInt : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hg.norm.pow 2) (K ^ 2) (hGBound12.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have ir : Integrable (fun x => ‖r x‖ ^ 2) μ :=
    Integrable.of_bound (hr.norm.pow 2) (K ^ 2) (hrBound.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hProdInt : Integrable (fun x => g x * starRingEnd ℂ (r x)) μ :=
    Integrable.of_bound (hg.mul hr.star) (K * K) (hK.mono fun x hx => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul hx.1 hx.2 (norm_nonneg _) ((norm_nonneg _).trans hx.1))
  have hExpand22 : ∀ x, ‖g x - r x‖ ^ 2 = ‖g x‖ ^ 2 + ‖r x‖ ^ 2 - 2 * (g x * starRingEnd ℂ (r x)).re := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  have hReInt : Integrable (fun x => (g x * starRingEnd ℂ (r x)).re) μ := hProdInt.re
  have hReIntZero : ∫ x, (g x * starRingEnd ℂ (r x)).re ∂μ = 0 := by
    exact (integral_re hProdInt).trans (by rw [h0]; simp)
  have hDiffSqInt : Integrable (fun x => ‖g x - r x‖ ^ 2) μ := by
    simp_rw [hExpand22]
    exact (hgSqInt.add ir).sub (hReInt.const_mul 2)
  have hint : ∫ x, ‖g x - r x‖ ^ 2 ∂μ = ∫ x, ‖g x‖ ^ 2 ∂μ + ∫ x, ‖r x‖ ^ 2 ∂μ := by
    have hSumSqInt : Integrable (fun x => ‖g x‖ ^ 2 + ‖r x‖ ^ 2) μ := hgSqInt.add ir
    simp_rw [hExpand22]
    rw [integral_sub hSumSqInt (hReInt.const_mul 2), integral_add hgSqInt ir, integral_const_mul, hReIntZero]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hgSqInt (Eventually.of_forall fun x => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hDiffSqInt (Eventually.of_forall fun x => by positivity), hint]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun x => by positivity))

private lemma mass_eq_lintegral_withDensity {B : Set (ComplexVec n)} {φ f : ComplexVec n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hf : AEMeasurable f (volume.restrict B)) (hFNonneg5 : ∀ ξ, 0 ≤ f ξ) :
    mass2 B f φ = ∫⁻ ξ, ENNReal.ofReal (f ξ)
      ∂((volume.restrict B).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  have hd : AEMeasurable (fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) (volume.restrict B) :=
    (Real.measurable_exp.comp_aemeasurable hφ.neg).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd hf.ennreal_ofReal, mass2]
  refine lintegral_congr fun ξ => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hFNonneg5 ξ), mul_comm]

private lemma finite_weighted_ball_of_lower_bound {y : ComplexVec n} {r : ℝ} {φ : ComplexVec n → ℝ} {b : ℝ}
    (hφ : ∀ ξ ∈ ball y r, b ≤ φ ξ) :
    IsFiniteMeasure ((volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (-φ ξ)) ∂volume.restrict (ball y r)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-b)) ∂volume.restrict (ball y r) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ξ hξ => ?_))
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hφ ξ hξ)))
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

private lemma norm_sum_sq_of_pairwise_zero {k : ℕ} (a : Fin k → ℂ) (h : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0) :
    ‖∑ i, a i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
  by_cases hj : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := hj
    have hz : ∀ i, i ≠ j → a i = 0 := fun i hij => (h i j hij).resolve_right hj
    rw [Finset.sum_eq_single j (fun i _ hij => hz i hij) (by simp),
      Finset.sum_eq_single j (fun i _ hij => by simp [hz i hij]) (by simp)]
  · simp only [not_exists, not_not] at hj
    simp [hj]

private lemma mass_sum_nonneg_mul {B : Set (ComplexVec n)} {k : ℕ} (f : Fin k → ComplexVec n → ℝ) (a : Fin k → ℝ) {φ : ComplexVec n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (ha : ∀ i, 0 ≤ a i) (hFNonneg5 : ∀ i ξ, 0 ≤ f i ξ)
    (hf : ∀ i, Continuous (f i)) :
    mass2 B (fun ξ => ∑ i, a i * f i ξ) φ = ∑ i, ENNReal.ofReal (a i) * mass2 B (f i) φ := by
  have he : AEMeasurable (fun ξ => Real.exp (-φ ξ)) (volume.restrict B) :=
    Real.measurable_exp.comp_aemeasurable hφ.neg
  unfold mass2
  have hExpand22 : ∀ ξ, ENNReal.ofReal ((∑ i, a i * f i ξ) * Real.exp (-φ ξ)) =
      ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (f i ξ * Real.exp (-φ ξ)) := by
    intro ξ
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (ha i) (hFNonneg5 i ξ)) (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (ha i)]
  simp_rw [hExpand22]
  refine (lintegral_finsetSum' (f := fun i y => ENNReal.ofReal (a i) * ENNReal.ofReal (f i y * Real.exp (-φ y)))
    _ fun i _ => ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
  · exact (((hf i).aemeasurable.mul he).ennreal_ofReal).const_mul _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma disjoint_test_sum_mass_identities {B : Set (ComplexVec n)} {k : ℕ} {g : Fin k → ComplexVec n → ℂ} {φ : ComplexVec n → ℝ}
    (hφ : AEMeasurable φ (volume.restrict B)) (hg : ∀ i, isTestFunctionOn B (g i))
    (hd : Pairwise fun i j => Disjoint (tsupport (g i)) (tsupport (g j))) (c : Fin k → ℂ) :
    isTestFunctionOn B (fun ξ => ∑ i, c i * g i ξ) ∧
    mass2 B (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) φ = ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * mass2 B (fun ξ => ‖g i ξ‖ ^ 2) φ ∧
    mass2 B (fun ξ => normSq2 fun j => wirtingerDbar (fun z => ∑ i, c i * g i z) ξ (restrictToVar j)) φ =
      ∑ i, ENNReal.ofReal (‖c i‖ ^ 2) * mass2 B (fun ξ => normSq2 fun j => wirtingerDbar (g i) ξ (restrictToVar j)) φ := by
  have hout : ∀ ξ i j, i ≠ j → ξ ∉ tsupport (g i) ∨ ξ ∉ tsupport (g j) := by
    intro ξ i j hij
    by_contra hc
    simp only [not_or, not_not] at hc
    exact Set.disjoint_left.mp (hd hij) hc.1 hc.2
  have hdiff : ∀ i ξ, DifferentiableAt ℝ (g i) ξ := fun i ξ =>
    ((hg i).1.differentiable (by simp)) ξ
  have hDbarLinear : ∀ ξ v, wirtingerDbar (fun z => ∑ i, c i * g i z) ξ v = ∑ i, c i * wirtingerDbar (g i) ξ v := by
    intro ξ v
    have hf : fderiv ℝ (fun z => ∑ i, c i * g i z) ξ = ∑ i, c i • fderiv ℝ (g i) ξ := by
      rw [fderiv_fun_sum fun i _ => (hdiff i ξ).const_mul (c i)]
      exact Finset.sum_congr rfl fun i _ => fderiv_const_mul (hdiff i ξ) (c i)
    simp only [wirtingerDbar, hf, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hDbarOutside : ∀ i ξ v, ξ ∉ tsupport (g i) → wirtingerDbar (g i) ξ v = 0 := by
    intro i ξ v hξ
    simp [wirtingerDbar, fderiv_of_notMem_tsupport ℝ hξ]
  have hcont : ∀ i, Continuous (g i) := fun i => (hg i).1.continuous
  have hDbarCont : ∀ i v, Continuous fun ξ => wirtingerDbar (g i) ξ v := by
    intro i v
    have h1 : Continuous (fderiv ℝ (g i)) := (hg i).1.continuous_fderiv (by simp)
    unfold wirtingerDbar
    fun_prop
  have hsub : tsupport (fun ξ => ∑ i, c i * g i ξ) ⊆ ⋃ i, tsupport (g i) := by
    refine closure_minimal (fun ξ hξ => ?_) (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    exact Set.mem_iUnion.2 ⟨i, subset_tsupport _ (right_ne_zero_of_mul hi)⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (hg i).1
  · exact IsCompact.of_isClosed_subset (isCompact_iUnion fun i => (hg i).2.1) (isClosed_tsupport _) hsub
  · exact hsub.trans (Set.iUnion_subset fun i => (hg i).2.2)
  · have hFunEq8 : (fun ξ => ‖∑ i, c i * g i ξ‖ ^ 2) = fun ξ => ∑ i, ‖c i‖ ^ 2 * ‖g i ξ‖ ^ 2 := by
      funext ξ
      rw [norm_sum_sq_of_pairwise_zero]
      · simp [mul_pow]
      · intro i j hij
        rcases hout ξ i j hij with h | h
        · exact Or.inl (by simp [image_eq_zero_of_notMem_tsupport h])
        · exact Or.inr (by simp [image_eq_zero_of_notMem_tsupport h])
    rw [hFunEq8, mass_sum_nonneg_mul _ _ hφ (fun i => sq_nonneg _) (fun i ξ => sq_nonneg _)
      (fun i => ((hcont i).norm.pow 2))]
  · have hFunEq8 : (fun ξ => normSq2 fun j => wirtingerDbar (fun z => ∑ i, c i * g i z) ξ (restrictToVar j)) =
        fun ξ => ∑ i, ‖c i‖ ^ 2 * normSq2 fun j => wirtingerDbar (g i) ξ (restrictToVar j) := by
      funext ξ
      simp only [normSq2, hDbarLinear, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sum_sq_of_pairwise_zero]
      · simp [mul_pow]
      · intro i i' hii
        rcases hout ξ i i' hii with h | h
        · exact Or.inl (by simp [hDbarOutside i ξ _ h])
        · exact Or.inr (by simp [hDbarOutside i' ξ _ h])
    have hNormCont : ∀ i, Continuous fun ξ => normSq2 fun j => wirtingerDbar (g i) ξ (restrictToVar j) := fun i => by
      unfold normSq2
      exact continuous_finsetSum _ fun j _ => (hDbarCont i _).norm.pow 2
    have hNormNonneg : ∀ i ξ, 0 ≤ normSq2 fun j => wirtingerDbar (g i) ξ (restrictToVar j) := fun i ξ => by
      unfold normSq2
      positivity
    rw [hFunEq8, mass_sum_nonneg_mul (fun i ξ => normSq2 fun j => wirtingerDbar (g i) ξ (restrictToVar j)) (fun i => ‖c i‖ ^ 2) hφ
      (fun i => sq_nonneg _) hNormNonneg hNormCont]

theorem weighted_independence_step : JointComparisonStep := by
  intro hL hAux hWeightExists hS hConstExists n Z w hn hw
  obtain ⟨a, ha⟩ := hConstExists n Z
  refine ⟨a, fun C => ?_⟩
  obtain ⟨U, t, y, hU, hy⟩ := exists_nonempty_period_chart hS Z
  obtain ⟨r, hr, b, c, hc, hBallInU, hwr, hWeightBound, hdr⟩ := exists_ball_with_graph_weight_bounds hw hU hy
  obtain ⟨hExistence, hL2Estimate⟩ := ha U t y r hU hBallInU
  obtain ⟨τ, hτ, hEventually46⟩ := hWeightExists n y r (fun ξ => w (ξ, t ξ)) (fun ξ => Real.log (1 + normSq2 ξ))
    contDiff_log_one_add_sq_norm (hAux n y r b c _ hn hr hc hwr hWeightBound hdr) (C + 2 * hExistence)
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hEventually46, eventually_ge_atTop 1] with m hExistsData hm1
  obtain ⟨k, g, hk, hgt, hgd, hgm⟩ := hExistsData
  have hm : (0 : ℝ) < m := by exact_mod_cast hm1
  have hTauMPos : 0 < τ * m := mul_pos hτ.1 hm
  set φ : ComplexVec n → ℝ := fun ξ => m * w (ξ, t ξ) + τ * m * Real.log (1 + normSq2 ξ) with hφ
  have hPhiEq : (m : ℝ) • ((fun ξ => w (ξ, t ξ)) + τ • fun ξ => Real.log (1 + normSq2 ξ)) = φ := by
    funext ξ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hφ]; ring
  simp only [hPhiEq] at hgm
  have hPhiMeas : AEMeasurable φ (volume.restrict (ball y r)) :=
    ((aemeasurable_of_upperSemicontinuousOn isOpen_ball hwr.1).const_mul _).add
      (contDiff_log_one_add_sq_norm.continuous.aemeasurable.const_mul _)
  have hPhiLower : ∀ ξ ∈ ball y r, -(m * b) ≤ φ ξ := by
    intro ξ hξ
    have h1 := (abs_le.mp (hWeightBound ξ hξ)).1
    have h0 : 0 ≤ normSq2 ξ := Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ τ * m * Real.log (1 + normSq2 ξ) := mul_nonneg hTauMPos.le (Real.log_nonneg (by linarith))
    simp only [hφ]; nlinarith
  set μ := (volume.restrict (ball y r)).withDensity fun ξ => ENNReal.ofReal (Real.exp (-φ ξ)) with hμ
  have : IsFiniteMeasure μ := finite_weighted_ball_of_lower_bound hPhiLower
  have hac : μ ≪ volume.restrict (ball y r) := withDensity_absolutelyContinuous _ _
  have hint : ∀ f : ComplexVec n → ℂ, ContinuousOn f (ball y r) → (∃ K, ∀ ξ ∈ ball y r, ‖f ξ‖ ≤ K) →
      Integrable f μ := by
    rintro f hf ⟨K, hK⟩
    exact Integrable.of_bound ((hf.aestronglyMeasurable measurableSet_ball).mono_ac hac) K
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball hK))
  have hball : ball y r ⊆ U := ball_subset_closedBall.trans hBallInU
  have hRestrict : ∀ h, Z.isHolomorphicOnBranches h → ContinuousOn (fun ξ => h (ξ, t ξ)) (ball y r) ∧
      ∃ K, ∀ ξ ∈ ball y r, ‖h (ξ, t ξ)‖ ≤ K := by
    intro h hh
    obtain ⟨K, hK⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn ((hh U t hU).continuousOn.mono hBallInU)
    exact ⟨(hh U t hU).continuousOn.mono hball, K, fun ξ hξ => hK ξ (ball_subset_closedBall hξ)⟩
  have hgCont : ∀ i, Continuous (g i) := fun i => (hgt i).1.1.continuous
  have hgb : ∀ i, ∃ K, ∀ ξ, ‖g i ξ‖ ≤ K := fun i => (hgCont i).bounded_above_of_compact_support (hgt i).1.2.1
  set P : (ComplexVec n × ℂ → ℂ) → Prop := fun h => Z.isHolomorphicOnBranches h ∧
    Z.hasUniformWeightedMassBound a (fun p => m * w p + τ * m * Real.log (1 + normSq2 p.1)) h with hP
  let res : (ComplexVec n × ℂ → ℂ) → (Z.periodPoints2 → ℂ) := fun h p => h p
  have key : ∀ d < k, ∀ v : Fin d → (Z.periodPoints2 → ℂ), (∀ j, v j ∈ res '' {h | P h}) →
      ∃ s ∈ res '' {h | P h}, s ∉ Submodule.span ℂ (range v) := by
    intro d hdk v hExistsH
    choose h' hh' hv' using hExistsH
    have hPairInt : ∀ i j, Integrable (fun ξ => g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) μ := by
      intro i j
      obtain ⟨K1, hK1⟩ := hgb i
      obtain ⟨hcj, K2, hK2⟩ := hRestrict (h' j) (hh' j).1
      refine hint _ ((hgCont i).continuousOn.mul (Complex.continuous_conj.comp_continuousOn hcj)) ⟨K1 * K2, ?_⟩
      intro ξ hξ
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hK1 ξ) (hK2 ξ hξ) (norm_nonneg _) ((norm_nonneg _).trans (hK1 ξ))
    obtain ⟨cf, hcfNe, hcf⟩ := exists_nonzero_left_kernel_of_lt hdk
      (fun i j => ∫ ξ, g i ξ * starRingEnd ℂ (h' j (ξ, t ξ)) ∂μ)
    obtain ⟨hGProps, hGOrth, hGNe⟩ := disjoint_test_sum_mass_identities hPhiMeas (fun i => (hgt i).1) hgd cf
    set G : ComplexVec n → ℂ := fun ξ => ∑ i, cf i * g i ξ with hG
    obtain ⟨h0, hh0Mem, hh0L2, hest⟩ := hL2Estimate (fun p => (m : ℝ) * w p) (τ * m) G
      (graph_weight_condition_pos_mul hL hw hm) hTauMPos hGProps
    refine ⟨res h0, ⟨h0, ⟨hh0Mem, hh0L2⟩, rfl⟩, fun hmem => ?_⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    simp only [← hv'] at he
    have hh0Expand : ∀ ξ ∈ ball y r, h0 (ξ, t ξ) = ∑ j, e j * h' j (ξ, t ξ) := by
      intro ξ hξ
      have hp : (ξ, t ξ) ∈ Z.periodPoints2 := hU.2.2 ξ (hball hξ)
      have := congrFun he ⟨_, hp⟩
      simpa [res] using this.symm
    have hOrthogonal : ∫ ξ, G ξ * starRingEnd ℂ (h0 (ξ, t ξ)) ∂μ = 0 := by
      have hae : (fun ξ => G ξ * starRingEnd ℂ (h0 (ξ, t ξ))) =ᵐ[μ]
          fun ξ => ∑ j, starRingEnd ℂ (e j) * ∑ i, cf i * (g i ξ * starRingEnd ℂ (h' j (ξ, t ξ))) := by
        refine hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ => ?_)
        simp only [hG, hh0Expand ξ hξ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [integral_congr_ae hae, integral_finsetSum _ fun j _ =>
        (integrable_finsetSum _ fun i _ => (hPairInt i j).const_mul _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hPairInt i j).const_mul _]
      simp only [integral_const_mul]
      rw [hcf j, mul_zero]
    obtain ⟨hh0Bdd, K0, hK0⟩ := hRestrict h0 hh0Mem
    obtain ⟨boundG, hKG⟩ := hGProps.1.continuous.bounded_above_of_compact_support hGProps.2.1
    have hMassBound := lintegral_sq_le_sub_of_orthogonal (μ := μ) (K := max boundG K0)
      hGProps.1.continuous.aestronglyMeasurable ((hh0Bdd.aestronglyMeasurable measurableSet_ball).mono_ac hac)
      (Eventually.of_forall fun ξ => (hKG ξ).trans (le_max_left _ _))
      (hac.ae_le (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ =>
        (hK0 ξ hξ).trans (le_max_right _ _))) hOrthogonal
    have hNormSqMeas : AEMeasurable (fun ξ => ‖G ξ‖ ^ 2) (volume.restrict (ball y r)) :=
      (hGProps.1.continuous.norm.pow 2).aemeasurable
    have hMassLe : mass2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≤
        mass2 (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ := by
      rw [mass_eq_lintegral_withDensity hPhiMeas hNormSqMeas (fun _ => by positivity),
        mass_eq_lintegral_withDensity hPhiMeas (f := fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2)
          (((hGProps.1.continuous.continuousOn.sub hh0Bdd).norm.pow 2).aestronglyMeasurable
            measurableSet_ball).aemeasurable (fun _ => by positivity)]
      exact hMassBound
    have hWeightedLe : ENNReal.ofReal (τ * m) * mass2 (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ ≤
        hExistence * mass2 (ball y r) (fun ξ => normSq2 fun j => wirtingerDbar G ξ (restrictToVar j)) φ := hest
    have hpk : ((C + 2 * hExistence : NNReal) : ENNReal) * mass2 (ball y r) (fun ξ => normSq2 fun j => wirtingerDbar G ξ (restrictToVar j)) φ ≤
        ENNReal.ofReal (τ * m) * mass2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ := by
      rw [hGNe, hGOrth, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (τ * m))]
      exact mul_le_mul_of_nonneg_left (hgm i).le (by positivity)
    obtain ⟨i0, hi0Ne⟩ := Function.ne_iff.mp hcfNe
    have hMassNeZero : mass2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ 0 := by
      rw [hGOrth]
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ i0)))
      refine ENNReal.mul_pos (by simpa using hi0Ne) fun h => ?_
      have := (hgm i0)
      rw [h, mul_zero] at this
      exact (ENNReal.not_lt_zero this)
    have hMassNeTop : mass2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ ≠ ⊤ := by
      rw [mass_eq_lintegral_withDensity hPhiMeas hNormSqMeas (fun _ => by positivity)]
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hKG ξ) 2)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
    set x := ENNReal.ofReal (τ * m) * mass2 (ball y r) (fun ξ => ‖G ξ‖ ^ 2) φ with hx
    have hx0 : x ≠ 0 := mul_ne_zero (by simpa using hTauMPos) hMassNeZero
    have hxNeTop : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMassNeTop
    have hchain : 2 * x ≤ x := by
      calc 2 * x ≤ 2 * (ENNReal.ofReal (τ * m) * mass2 (ball y r) (fun ξ => ‖G ξ - h0 (ξ, t ξ)‖ ^ 2) φ) := by
            gcongr; exact mul_le_mul_of_nonneg_left hMassLe (by positivity)
        _ ≤ 2 * (hExistence * mass2 (ball y r) (fun ξ => normSq2 fun j => wirtingerDbar G ξ (restrictToVar j)) φ) := by gcongr
        _ ≤ ((C + 2 * hExistence : NNReal) : ENNReal) * mass2 (ball y r) (fun ξ => normSq2 fun j => wirtingerDbar G ξ (restrictToVar j)) φ := by
            rw [← mul_assoc]; gcongr; push_cast; exact le_add_self
        _ ≤ x := hpk
    rw [two_mul] at hchain
    exact (not_le.mpr (ENNReal.lt_add_right hxNeTop hx0)) hchain
  obtain ⟨v, hvMem, hvSpec⟩ := exists_independent_of_escape_span2 (res '' {h | P h}) k key
  choose h hh hres using hvMem
  refine ⟨k, h, le_trans ?_ hk, fun i => hh i, fun cc hcc => ?_⟩
  · have : (0 : ℝ) ≤ τ * m ^ n := by have := hτ.1; positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_self_add) this
  · have := Fintype.linearIndependent_iff.mp hvSpec cc (by
      funext p
      simp only [← hres, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hcc p p.2)
    exact funext this

end ArithmeticCore.Hyperbolic2
