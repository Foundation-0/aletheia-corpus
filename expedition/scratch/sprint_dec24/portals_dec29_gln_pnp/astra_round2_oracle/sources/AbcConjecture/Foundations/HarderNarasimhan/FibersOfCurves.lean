module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveFiltrations
import AbcConjecture.Foundations.HarderNarasimhan.FiniteCurves.Approximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

private theorem tendsto_inner_fiber (ξ η : CurveFiltration Λ M) :
    Tendsto (fun s => ip (ξ.fib s) (η.fib s)) cofinite (𝓝 (ip ξ η)) :=
  Fil.tendsto_inner_mapVal (L' := M.Sub Unit) (l := cofinite) Cv.ev Cv.val_ev Cv.top_ev
    (fun x y => Cv.tendsto_inf x y) ξ η

namespace Curve
variable (c c' : Curve M) (f : ℕ)
theorem toStrongCurve_fib (s : OnePoint K) : (c.toStrongCurve Λ f).fib s = c.fib (pt (Λ.root f s)) := rfl
theorem inner_toStrongCurve : ip (c.toStrongCurve Λ f) (c'.toStrongCurve Λ f) = c.genericProduct c' :=
  tendsto_nhds_unique (tendsto_inner_fiber _ _)
    ((c.tendsto_genericProduct c').comp (Function.LeftInverse.injective (Λ.up_root f)).tendsto_cofinite)
theorem con_toStrongCurve (s : OnePoint K) (z : M.F) :
    CurveFiltration.con s z (c.toStrongCurve Λ f) = c.con (nodeMat (Λ.root f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (Subbundle₂.const S).conAt Λ f s z = Cv.con s z (Cv.cst Λ S) := fun S => by
    rw [← Cv.con_gen s z f _ (Subbundle₂.const_finDeg S).1, FiniteCurves.gen_eq_cst rfl]
  have top : Cv.con s z (⊤ : Cv Λ M) = z.mean := by rw [← Cv.cst_top, Cv.con_cst, Fil.inner_ind_top₂]
  have step : ∀ a, Cv.con s z ((c.toStrongCurve Λ f).step a) = (c.step a).conAt Λ f s z := fun a =>
    Cv.con_gen s z f _ (c.deg a)
  have int := FiniteCurves.integrable_step c (·.conAt Λ f s z) (by rw [const, Cv.con_cst, Fil.ind_bot, coneInner_zero_left])
  rw [const, Cv.cst_top] at int
  rw [CurveFiltration.con, Fil.choquet_eq_integral (by simpa only [step] using int), Curve.con, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.Q_pos f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, Fil.mean_smul, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, Subbundle₂.conAt]
theorem degree_toStrongCurve_le : (c.toStrongCurve Λ f).HasFiniteCurveDegree ∧ (c.toStrongCurve Λ f).dg ≤ c.dg / Λ.Q f := by
  have le : (c.toStrongCurve Λ f).IntegratedDegree ≤ ENNReal.ofReal (c.dg / Λ.Q f) := by
    rw [Curve.dg, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((FiniteCurves.integrable_degree_step₂ c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).subbundle_degree_nonneg (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => Cv.degree_gen_le_div f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.curve_degree_nonneg₂ (Λ.Q f).coe_nonneg) le⟩
end Curve
namespace CurveFiltration
variable (ξ η : CurveFiltration Λ M) (s : OnePoint K) (z z' : M.F)
theorem exists_curve {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : Curve M, dist ξ (c.toStrongCurve Λ f) ≤ ε ∧ dist η (c'.toStrongCurve Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((FiniteCurves.eventually_curve_near ξ hε).and (FiniteCurves.eventually_curve_near η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem exists_curve_degree_le (h : ξ.HasFiniteCurveDegree) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : Curve M, dist ξ (c.toStrongCurve Λ f) ≤ ε ∧ c.dg / Λ.Q f ≤ ξ.dg + ε :=
  ((eventually_ge_atTop f₀).and (FiniteCurves.eventually_exists_curve_degree_le h hε)).exists
theorem curveDegree_le_liminf (x : ℕ → CurveFiltration Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.IntegratedDegree ≤ liminf (fun n => (x n).IntegratedDegree) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (FiniteCurves.lowerSemicontinuous_curveDegree ξ c hc)).mono fun _ => le_of_lt)
theorem fib_law : (ξ.fib s).law = ξ.law := Fil.law_mapVal ..
theorem nrm_fib : nrm (ξ.fib s) = nrm ξ := (Fil.inner_le_mapVal _ _ _ ξ ξ).2
theorem fib_smul (a : ℝ≥0) : (a • ξ).fib s = a • ξ.fib s := Fil.mapVal_smul ..
theorem inner_le_inner_fiber : ip ξ η ≤ ip (ξ.fib s) (η.fib s) := (Fil.inner_le_mapVal _ _ _ ξ η).1
theorem dist_fib_le : dist (ξ.fib s) (η.fib s) ≤ dist ξ η :=
  ((Fil.mapVal_lip (Cv.ev s) (Cv.val_ev s) (Cv.top_ev s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_inner_fiber_cofinite : Tendsto (fun s => ip (ξ.fib s) (η.fib s)) cofinite (𝓝 (ip ξ η)) :=
  HarderNarasimhan.tendsto_inner_fiber ξ η
theorem fib_box (h : ip (ξ.fib s) (η.fib s) ≤ ip ξ η) : fib (ξ ⊞₂ η) s = ξ.fib s ⊞₂ η.fib s :=
  Fil.mapVal_box _ _ _ ξ η (h.antisymm (inner_le_inner_fiber ξ η s))
theorem ext_fib (h : ∀ s, ξ.fib s = η.fib s) : ξ = η :=
  Fil.ext (funext fun a => Cv.ext fun s => congrArg (·.step a) (h s))
theorem cst_fib : (cst Λ z).fib s = z := rfl
theorem inner_const₂ : ip (cst Λ z) (cst Λ z') = ip z z' := Fil.product_mapVal _ _ _ Cv.cst_inf z z'
theorem cst_smul (a : ℝ≥0) : cst Λ (a • z) = a • cst Λ z := Fil.mapVal_smul ..
theorem curveDegree_const : (cst Λ z).IntegratedDegree = 0 := (lintegral_congr fun a => Cv.degree_const₃ (z.step a)).trans lintegral_zero
end CurveFiltration
end HarderNarasimhan
end AbcFoundations
