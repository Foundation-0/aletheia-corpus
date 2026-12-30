module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveContact.FiniteCurves

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace CurveContact

variable (ξ η : CurveFiltration Λ M) (s : OnePoint K) (z z' : M.F) (x : Cv Λ M)

section Density
@[reducible] local instance metricSpace_curveLattice : MetricSpace (Cv Λ M) := ValLat.metric

private theorem continuous_of_sqrt {Y : Type*} [PseudoMetricSpace Y] {F : Cv Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(d1 x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => d1 x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem continuous_curveContact : Continuous (Cv.con s z : Cv Λ M → ℝ) := continuous_of_sqrt (nrm z) fun x y =>
  abs_sub_le_iff.2 ⟨Cv.con_sub_le s z x y, d1_comm x y ▸ Cv.con_sub_le s z y x⟩

private theorem continuous_ind : Continuous (Fil.ind : Cv Λ M → CurveFiltration Λ M) := continuous_of_sqrt 1 fun x y => by
  rw [← Fil.dist_ind_sq, Real.sqrt_sq dist_nonneg, one_mul]

private theorem le_of_gen {F G : Cv Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : Curve M), c.toStrongCurve Λ f = Fil.ind x → F x ≤ G x) (x : Cv Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, near, -⟩ := Cv.exists_gen_pair x x (half_pos hε)
  exact ⟨_, h _ f _ (toStrongCurve_indCurve 𝔟 fin f), near.trans_lt (half_lt_self hε)⟩

theorem inner_const_le_curveContact : ip (Fil.ind x) (CurveFiltration.cst Λ z) ≤ Cv.con s z x := by
  refine le_of_gen (continuous_coneInner.comp (continuous_ind.prodMk continuous_const)) (continuous_curveContact s z)
    (fun x f c e => ?_) x
  have := fin_box (Λ := Λ) c f s 0 z
  rwa [e, zero_box, con_ind, con_ind, Cv.con_zero, zero_add, coneInner_comm] at this

theorem curveContact_le_inner : Cv.con s z x ≤ ip (Fil.ind (x.1 s)) z := by
  have fib : ∀ x : Cv Λ M, CurveFiltration.fib (Fil.ind x) s = Fil.ind (x.1 s) := fun x => Fil.mapVal_ind ..
  have cont : Continuous fun x : Cv Λ M => CurveFiltration.fib (Fil.ind x) s :=
    (Fil.mapVal_lip (Cv.ev s) (Cv.val_ev s) (Cv.top_ev s)).continuous.comp continuous_ind
  rw [← fib]
  refine le_of_gen (continuous_curveContact s z) (continuous_coneInner.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := fin_le_fib (Λ := Λ) c f s z
  rwa [e, con_ind, coneInner_comm] at this

theorem lipschitz_curveContact_sub_le : Cv.con s z x - Cv.con s z' x ≤ dist z z' * nrm (Fil.ind x) := by
  refine le_of_gen ((continuous_curveContact s z).sub (continuous_curveContact s z'))
    ((continuous_ind.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := fin_lip (Λ := Λ) c f s z z'
  rwa [e, con_ind, con_ind] at this
end Density

theorem continuous_curveContact_label : Continuous fun z : M.F => Cv.con s z x := by
  refine (LipschitzWith.of_le_add_mul' (nrm (Fil.ind x)) fun z z' => ?_).continuous
  linarith [lipschitz_curveContact_sub_le s z z' x]

theorem measurable_step : Measurable fun a => Cv.con s z (ξ.step a) := by
  have incr : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => Cv.con s y' (ξ.step a) - Cv.con s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [Cv.con_incr_mono s (ξ.anti hab) h]
  simpa [Cv.con_zero] using (incr (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (incr (le_sup_left : z ≤ z ⊔ 0))

theorem integrable_con : Integrable (Fil.integrand (Cv.con s z) ξ) := by
  refine Fil.integrable_integrand_of_le (measurable_step ξ s z) ?_ ?_
    fun a => ⟨inner_const_le_curveContact s z _, curveContact_le_inner s z _⟩
  · simpa only [con_top, CurveFiltration.cst, Fil.mean_mapVal] using Fil.integrable_layer ξ (CurveFiltration.cst Λ z)
  · simpa only [con_top] using! Fil.integrable_layer (ξ.fib s) z

private theorem abs_integrand_le {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |Fil.integrand (Cv.con s z) ξ a| ≤ |Fil.integrand (Cv.con s z₁) ξ a| + |Fil.integrand (Cv.con s z₂) ξ a| := by
  simp only [Fil.integrand]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [Cv.con_incr_mono s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [Cv.con_incr_mono s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [con_bot] using Cv.con_incr_mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [con_bot] using Cv.con_incr_mono s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendsto_curveFiltration_contact_clip : Tendsto (fun A : ℝ≥0 => CurveFiltration.con s (z.clip A) ξ) atTop (𝓝 (CurveFiltration.con s z ξ)) := by
  simp only [CurveFiltration.con, Fil.choquet_eq_integrand (integrable_con ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (integrable_con ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => abs_integrand_le ξ s (z.clip_mem_Icc_inf_zero_sup_zero A).1 (z.clip_mem_Icc_inf_zero_sup_zero A).2 a)
    ((integrable_con ξ s _).abs.add (integrable_con ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : Cv Λ M, Tendsto (fun A : ℝ≥0 => Cv.con s (z.clip A) x) atTop (𝓝 (Cv.con s z x)) := fun x =>
    ((continuous_curveContact_label s x).tendsto z).comp z.tendsto_clip
  simp only [Fil.integrand]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem abs_incr_le {R : ℝ} (hz : z.Within R) (x y : Cv Λ M) (h : y ≤ x) :
    |Cv.con s z x - Cv.con s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : Cv Λ M), Cv.con s (Fil.const c : M.F) x = c * val x := fun c x => by
    rw [← Fil.zero_addConst, Cv.con_addConst, Cv.con_zero, zero_add]
  have low := Cv.con_incr_mono s h (z := Fil.const (-R)) (z' := z) fun a => by
    rw [Fil.const_step]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := Cv.con_incr_mono s h (z := z) (z' := Fil.const R) fun a => by
    rw [Fil.const_step]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem continuous_contact_clip (A : ℝ≥0) : Continuous (CurveFiltration.con s (z.clip A) : CurveFiltration Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(mass (Cv Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (Fil.choquet_sub_le_of_d1 A.coe_nonneg
    (sub_le_d1_of_incr (abs_incr_le s _ (z.within_clip_self A))) (integrable_con ξ s _) (integrable_con η s _))

end CurveContact
end HarderNarasimhan
end AbcFoundations
