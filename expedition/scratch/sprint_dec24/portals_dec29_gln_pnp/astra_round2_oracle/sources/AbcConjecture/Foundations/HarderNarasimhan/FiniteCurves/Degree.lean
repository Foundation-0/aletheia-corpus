module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveFiltrations
public import AbcConjecture.Foundations.Preliminaries.Filtrations.FiniteSteps

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace FiniteCurves

def deg₀ (x : Cv Λ M) : EReal := -(x.dg : EReal)

theorem curve_degree_top : Cv.dg (⊤ : Cv Λ M) = 0 := Cv.cst_top (Λ := Λ) (M := M) ▸ Cv.degree_const₃ ⊤
theorem degree_bot₂ : Cv.dg (⊥ : Cv Λ M) = 0 := Cv.cst_bot (Λ := Λ) (M := M) ▸ Cv.degree_const₃ ⊥

omit [Infinite K] in
private theorem le_deg₀_iff {x : Cv Λ M} {c : EReal} : c ≤ deg₀ x ↔ c ≤ 0 ∧ x.dg ≤ (-c).toENNReal := by
  rw [deg₀, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem isDeg : Fil.IsDeg (deg₀ : Cv Λ M → EReal) where
  bot := by simp [deg₀, degree_bot₂]
  top := by simp [deg₀, curve_degree_top]
  ne_top x := by simp [deg₀]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [deg₀, deg₀, deg₀, deg₀, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact Cv.degree_sup_add_degree_inf_le x y
  usc := by
    let := ValLat.metric (L := Cv Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact le_deg₀_iff.2 ⟨(le_deg₀_iff.1 (hx 0)).1, Cv.curveDegree_le_of_tendsto x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (le_deg₀_iff.1 (hx i)).2⟩

theorem isHarderNarasimhan_zero : Fil.IsHarderNarasimhan (deg₀ : Cv Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [deg₀, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [Fil.zero_step]
  split_ifs <;> simp [deg₀, curve_degree_top, degree_bot₂]

theorem defect_eq (ξ : CurveFiltration Λ M) : Fil.defect deg₀ 0 ξ = ξ.IntegratedDegree := by
  simp [Fil.defect, CurveFiltration.IntegratedDegree, deg₀, sub_eq_add_neg]

theorem lowerSemicontinuous_curveDegree : LowerSemicontinuous (CurveFiltration.IntegratedDegree : CurveFiltration Λ M → ℝ≥0∞) :=
  funext (defect_eq (Λ := Λ) (M := M)) ▸ isHarderNarasimhan_zero.lowerSemicontinuous_defect isDeg

theorem degree_step_ne_top {ξ : CurveFiltration Λ M} (fin : (range ξ.step).Finite) (h : ξ.HasFiniteCurveDegree) (a : ℝ) : (ξ.step a).dg ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := Fil.exists_lt_step_eq fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem curveDegree_eq_of_finite {ξ : CurveFiltration Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).dg ≠ ∞) :
    ξ.IntegratedDegree = ENNReal.ofReal (∫ a, (ξ.step a).dg.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Fil.integrable_comp_step fin (fun S => S.dg.toReal) (by simp [degree_bot₂]) (by simp [curve_degree_top]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), CurveFiltration.IntegratedDegree]

theorem exists_finite_degree_le {ξ : CurveFiltration Λ M} (h : ξ.HasFiniteCurveDegree) {ε : ℝ} (hε : 0 < ε) : ∃ y : CurveFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).dg ≠ ∞) ∧ dist ξ y < ε ∧ y.dg ≤ ξ.dg := by
  obtain ⟨y, fin, -, near, le⟩ := isHarderNarasimhan_zero.exists_finite_defect isDeg ξ hε
  rw [defect_eq, defect_eq] at le
  exact ⟨y, fin, degree_step_ne_top fin (ne_top_of_le_ne_top h le), near, ENNReal.toReal_mono h le⟩

theorem exists_finite (ξ : CurveFiltration Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : CurveFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).dg ≠ ∞) ∧ dist ξ y < ε := by
  have dense := Fil.dense_finite (𝒟 := {x : Cv Λ M | x.dg ≠ ∞}) (by simp [curve_degree_top]) (by simp [degree_bot₂])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (Cv.degree_sup_add_degree_inf_le x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, near⟩ := x.2 _ (half_pos hδ)
      exact ⟨Cv.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Cv.degree_gen_le_div f 𝔟 h),
        ((Cv.d1_le_iff x (Cv.gen Λ f 𝔟 h) _).2 near).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, near⟩

end FiniteCurves
end HarderNarasimhan
end AbcFoundations
