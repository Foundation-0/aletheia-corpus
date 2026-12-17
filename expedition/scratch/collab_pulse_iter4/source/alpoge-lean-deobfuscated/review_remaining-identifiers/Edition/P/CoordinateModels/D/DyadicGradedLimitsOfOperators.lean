/- Reading edition
Uses dyadic gradings to approximate operators and subobjects, defines graded limits for
operators and filtrations, and proves these limits respect products, sums, functional
calculus, unit actions and controlled approximation.
-/

module

public import P.CoordinateModels.M.MeasurableFunctionalCalculus
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.CoordinateModels.G.GradedOperatorFromFiltration
import P.CoordinateModels.C.ClosedPredicateFunctionalCalculus

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace GradingRep
variable (m : GradingRep M)
def dyadicGrading (k : ℕ) : IntegerGrading M := (m.exists_grading_of_opposite two_ne_zero k).choose
def gradedOperator (k : ℕ) (φ : Compatibility M) : Compatibility M := ((m.dyadicGrading k).exists_combined fun i => (m.dyadicGrading k).π i * φ).choose
def gradedSubmodule2 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.dyadicGrading k).upperTail i).mapEnd ((m.dyadicGrading k).π i)
def HasGradedOperatorLimit (φ φ₀ : Compatibility M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FiniteRankModel.growthRate (m.gradedOperator k φ - φ₀)) atTop (𝓝 0)
def HasGradedFiltrationLimit (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => ValuedLattice.dist2 (m.gradedSubmodule2 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ psiLimit2 : Compatibility M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem dyadic_grading_upper_tail (m : GradingRep M) (k : ℕ) (i : ℤ) : (m.dyadicGrading k).upperTail i = m.up.step (i / 2 ^ k) := by
  simpa [dyadicGrading] using (m.exists_grading_of_opposite two_ne_zero k).choose_spec.2.2.1 i
private theorem dyadic_grading_lower_tail_le (m : GradingRep M) (k : ℕ) (i : ℤ) :
    (m.dyadicGrading k).lowerTail i ≤ m.down2.step (-(i / 2 ^ k)) := by
  rw [show (m.dyadicGrading k).lowerTail i = _ from (m.exists_grading_of_opposite two_ne_zero k).choose_spec.2.2.2 i]
  exact iSup₂_le fun b hb => m.down2.anti (by push_cast at hb ⊢; exact hb.le)
private theorem stab_upper_tail (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) :
    Stab φ ((m.dyadicGrading k).upperTail i) := by
  rw [dyadic_grading_upper_tail]; exact h _
private theorem stab_dyadic_proj_of_cell_split (h : m.IsCellSplit S) (k : ℕ) (i : ℤ) : Stab ((m.dyadicGrading k).π i) S := by
  rw [show (m.dyadicGrading k).π i = _ from (m.exists_grading_of_opposite two_ne_zero k).choose_spec.1 i]; exact stab_diagonal h _
private theorem graded_operator_eq_integer_graded (m : GradingRep M) (k : ℕ) (φ : Compatibility M) :
    m.gradedOperator k φ = FunctionalCalculus.gradedOperator (m.dyadicGrading k) φ := rfl
private theorem graded_submodule_eq_integer_graded (m : GradingRep M) (k : ℕ) (S : M.Sub Unit) :
    m.gradedSubmodule2 k S = FunctionalCalculus.gradedSubmodule2 (m.dyadicGrading k) S := rfl

theorem graded_submodule_mono (h : S ≤ T) : m.gradedSubmodule2 k S ≤ m.gradedSubmodule2 k T :=
  FunctionalCalculus.graded_submodule_mono _ h

theorem HasGradedOperatorLimit.one2 : m.HasGradedOperatorLimit 1 1 :=
  ⟨fun _ => Stab.one2 _, by simp [graded_operator_eq_integer_graded, FunctionalCalculus.blockDiagonal_one2, FiniteRankModel.rank_eq_zero_iff2]⟩

private theorem HasGradedOperatorLimit.graded_operator_limit_zero_zero : m.HasGradedOperatorLimit 0 0 :=
  ⟨fun _ => Stab.topPath _, by simp [graded_operator_eq_integer_graded, FunctionalCalculus.blockDiagonal_zero2, FiniteRankModel.rank_eq_zero_iff2]⟩

theorem HasGradedOperatorLimit.mul (h : m.HasGradedOperatorLimit φ φ₀) (h' : m.HasGradedOperatorLimit ψ psiLimit2) : m.HasGradedOperatorLimit (φ * ψ) (φ₀ * psiLimit2) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FiniteRankModel.growth_rate_nonneg2 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [graded_operator_eq_integer_graded, FunctionalCalculus.graded_operator_mul (stab_upper_tail h.1 k) (stab_upper_tail h'.1 k),
    show ∀ a b c d : Compatibility M, a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by
      simp only [sub_mul, mul_sub]; abel]
  exact (FiniteRankModel.rank_add_le _ _).trans (add_le_add (FiniteRankModel.rank_mul_le_both _ _).1 (FiniteRankModel.rank_mul_le_both _ _).2)

private theorem HasGradedOperatorLimit.add (h : m.HasGradedOperatorLimit φ φ₀) (h' : m.HasGradedOperatorLimit ψ psiLimit2) : m.HasGradedOperatorLimit (φ + ψ) (φ₀ + psiLimit2) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FiniteRankModel.growth_rate_nonneg2 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [graded_operator_eq_integer_graded, FunctionalCalculus.blockDiagonal_add2, add_sub_add_comm]
  exact FiniteRankModel.rank_add_le _ _

private theorem HasGradedOperatorLimit.smul (c : K) (h : m.HasGradedOperatorLimit φ φ₀) : m.HasGradedOperatorLimit (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FiniteRankModel.growth_rate_nonneg2 _) (fun k => ?_) h.2⟩
  rw [graded_operator_eq_integer_graded, FunctionalCalculus.blockDiagonal_smul2, ← smul_sub]
  exact FunctionalCalculus.rank_smul_le _ _

private theorem HasGradedOperatorLimit.of_tendsto {a a₀ : ℕ → Compatibility M} (h : ∀ n, m.HasGradedOperatorLimit (a n) (a₀ n))
    (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => FiniteRankModel.growthRate (a n - φ)) atTop (𝓝 0))
    (hTendsto14 : Tendsto (fun n => FiniteRankModel.growthRate (a₀ n - φ₀)) atTop (𝓝 0)) : m.HasGradedOperatorLimit φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (FiniteRankModel.growth_rate_nonneg2 _),
    fun ε hε => ?_⟩⟩
  have hEpsThirdPos : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn₀⟩ :=
    ((lim.eventually (gt_mem_nhds hEpsThirdPos)).and (hTendsto14.eventually (gt_mem_nhds hEpsThirdPos))).exists
  filter_upwards [(h n).2.eventually (gt_mem_nhds hEpsThirdPos)] with k hk
  have e1 := FunctionalCalculus.rank_blockDiagonal_le (stab_upper_tail (fun b => (hφ b).sub2 ((h n).1 b)) k)
  rw [FunctionalCalculus.blockDiagonal_sub, FunctionalCalculus.rank_sub_comm φ, ← graded_operator_eq_integer_graded, ← graded_operator_eq_integer_graded] at e1
  linarith [FunctionalCalculus.growth_rate_sub_triangle (m.gradedOperator k φ) (m.gradedOperator k (a n)) φ₀,
    FunctionalCalculus.growth_rate_sub_triangle (m.gradedOperator k (a n)) (a₀ n) φ₀]

theorem HasGradedFiltrationLimit.of_cancels (h : m.CancelsOnSteps x) : m.HasGradedFiltrationLimit x x := fun a =>
  (tendsto_congr fun k => by
    rw [graded_submodule_eq_integer_graded, FunctionalCalculus.graded_submodule_eq_of_cell_split (stab_dyadic_proj_of_cell_split (h a) k), ValuedLattice.valDist_self]).2 tendsto_const_nhds

private theorem graded_step_le_shifted_step (h : m.CancelsOnSteps x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.gradedSubmodule2 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  have hz : m.CancelsOnSteps (x₀ ⊞₂ m.up) := m.of_equiv2.compatible_box h m.of_equiv2.compatible_left
  refine iSup_le fun i => ?_
  have h₁ : (x.step a ⊓ (m.dyadicGrading k).upperTail i).mapEnd ((m.dyadicGrading k).π i) ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) :=
    (SubmoduleModel.Sub.map_end_mono _ (by rw [dyadic_grading_upper_tail, ← e]; exact Filtration2.inf_step_le_box_step_add _ _ _ _)).trans
      (stab_dyadic_proj_of_cell_split (hz _) k i)
  have h₂ : (x.step a ⊓ (m.dyadicGrading k).upperTail i).mapEnd ((m.dyadicGrading k).π i) ≤ m.down2.step (-((i + 1 : ℤ) / 2 ^ k)) :=
    (endoMap_le_endoRange _ _).trans (((m.dyadicGrading k).range_proj_le_lowerTail (lt_add_one i)).trans (dyadic_grading_lower_tail_le m k (i + 1)))
  have h₃ := (le_inf h₁ h₂).trans (Filtration2.inf_step_le_box_step_add _ _ _ _)
  rwa [m.of_equiv2.box_opposite_cancel h,
    show a + (i : ℝ) / 2 ^ k + -(((i + 1 : ℤ) : ℝ) / 2 ^ k) = a - 1 / 2 ^ k by
    push_cast; ring] at h₃

private theorem tendsto_val_step_sub_inv_pow (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun i j hij =>
    x.anti (by gcongr <;> norm_num)
  have e : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                                                       linarith))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_pow] at hk
    exact (iInf_le _ k).trans (x.anti (by linarith))
  simpa only [e] using CompleteValuedLattice.tendsto_val_iInf anti

theorem HasGradedFiltrationLimit.of_same_law_and_box (h : m.CancelsOnSteps x₀) (law : x.extendedGroupLaw = x₀.extendedGroupLaw) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) :
    m.HasGradedFiltrationLimit x x₀ := fun a => by
  have hValStepEq : val (x.step a) = val (x₀.step a) := by rw [← Filtration2.distribution_Ici, ← Filtration2.distribution_Ici, law]
  refine squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun k => ?_)
    (by simpa only [sub_self, mul_zero] using
      ((tendsto_val_step_sub_inv_pow x₀ a).sub_const (val (x₀.step a))).const_mul 2)
  have hValStepPres : val (m.gradedSubmodule2 k (x.step a)) = val (x.step a) := FunctionalCalculus.dim_graded_submodule _ _
  have le₂ : x₀.step a ≤ x₀.step (a - 1 / 2 ^ k) :=
    x₀.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                linarith)
  have t := ValuedLattice.valDist_triangle (m.gradedSubmodule2 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ValuedLattice.valDist_of_le (graded_step_le_shifted_step h e k a),
    ValuedLattice.valDist_comm (x₀.step (a - 1 / 2 ^ k)) (x₀.step a),
    ValuedLattice.valDist_of_le le₂, hValStepPres, hValStepEq] at t
  linarith

section RealParameters
variable (N : GradingRep M) (a : ℝ)

private theorem indicator_Ici_operator_idempotent :
    N.subst_computed_inputs ((Set.Ici a).indicator 1) * N.subst_computed_inputs ((Set.Ici a).indicator 1) =
      N.subst_computed_inputs ((Set.Ici a).indicator 1) := by
  rw [GradingRep.subst_computed_inputs, ← funCalc_mul (.indicator3 measurableSet_Ici) (.indicator3 measurableSet_Ici),
    ← Set.inter_indicator_one, Set.inter_self]

private theorem range_compl_indicator_Ici_le_down :
    endoRange (1 - N.subst_computed_inputs ((Set.Ici a).indicator 1)) ≤ N.down2.step (-a) := by
  have e : 1 - N.subst_computed_inputs ((Set.Ici a).indicator 1) =
      N.subst_computed_inputs ((Set.Iic (- -a)).indicator 1) * N.subst_computed_inputs ((Set.Iio a).indicator 1) := by
    rw [neg_neg, GradingRep.subst_computed_inputs, GradingRep.subst_computed_inputs, GradingRep.subst_computed_inputs,
      ← funCalc_mul (.indicator3 measurableSet_Iic) (.indicator3 measurableSet_Iio),
      ← Set.inter_indicator_one, Set.inter_eq_right.2 Set.Iio_subset_Iic_self, sub_eq_iff_eq_add',
      ← funCalc_add (.indicator3 measurableSet_Ici) (.indicator3 measurableSet_Iio), ← Set.compl_Ici,
      Set.indicator_self_add_compl, funCalc_one]
  rw [e, ← N.endoRange_calc_Iic]
  exact endoRange_mul_le_left _ _

private theorem range_compl_indicator_Ici_eq_down (ha : N.up.extendedGroupLaw {a} = 0) :
    endoRange (1 - N.subst_computed_inputs ((Set.Ici a).indicator 1)) = N.down2.step (-a) := by
  refine FiniteRankModel.eq_of_le_of_dim_le (range_compl_indicator_Ici_le_down N a) ?_
  have h₁ : FiniteRankModel.size2 (endoRange (N.subst_computed_inputs ((Set.Ici a).indicator 1))) +
      FiniteRankModel.size2 (endoRange (1 - N.subst_computed_inputs ((Set.Ici a).indicator 1))) = M.mass2 :=
    FiniteRankModel.dim_add_eq_mass_of_isCompl (SubmoduleModel.Sub.isCompl_endoMap_one_sub (indicator_Ici_operator_idempotent N a))
  have h₂ := FiniteRankModel.dim_add_eq_mass_of_isCompl (N.of_equiv2.isCompl_step_of_no_atom ha)
  rw [N.endoRange_calc_Ici] at h₁
  linarith
end RealParameters

private theorem HasGradedOperatorLimit.indicator_Ici_of_no_atom {N N₀ : GradingRep M} (h : N.CancelsOnSteps m.up) (up : m.HasGradedFiltrationLimit N.up N₀.up)
    (down2 : m.HasGradedFiltrationLimit N.down2 N₀.down2)
    {a : ℝ} (ha : N₀.up.extendedGroupLaw {a} = 0) :
    m.HasGradedOperatorLimit (N.subst_computed_inputs ((Set.Ici a).indicator 1)) (N₀.subst_computed_inputs ((Set.Ici a).indicator 1)) := by
  have st : ∀ b, Stab (N.subst_computed_inputs ((Set.Ici a).indicator 1)) (m.up.step b) := fun b => stab_diagonal (h b) _
  refine ⟨st, squeeze_zero (fun _ => FiniteRankModel.growth_rate_nonneg2 _) (fun k => ?_)
    (by simpa using (up a).add (down2 (-a)))⟩
  refine (FunctionalCalculus.rank_sub_idem_le_rel_add_rel (indicator_Ici_operator_idempotent N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [N₀.endoRange_calc_Ici]
    refine (ValuedLattice.rel_mono_left ?_ _).trans (FunctionalCalculus.rel_le_dist4 _ _)
    rw [← N.endoRange_calc_Ici a]
    exact FunctionalCalculus.range_blockDiagonal_le_graded (stab_upper_tail st k)
  · rw [range_compl_indicator_Ici_eq_down N₀ a ha]
    refine (ValuedLattice.rel_mono_left ?_ _).trans (FunctionalCalculus.rel_le_dist4 _ _)
    rw [graded_operator_eq_integer_graded, ← FunctionalCalculus.blockDiagonal_one2 (m.dyadicGrading k), ← FunctionalCalculus.blockDiagonal_sub]
    exact (FunctionalCalculus.range_blockDiagonal_le_graded (stab_upper_tail (fun b => (Stab.one2 _).sub2 (st b)) k)).trans
      (FunctionalCalculus.graded_submodule_mono _ (range_compl_indicator_Ici_le_down N a))

theorem HasGradedOperatorLimit.subst_computed_inputs {N N₀ : GradingRep M} (h : N.CancelsOnSteps m.up) (up : m.HasGradedFiltrationLimit N.up N₀.up)
    (down2 : m.HasGradedFiltrationLimit N.down2 N₀.down2) (f : ℝ → K) :
    m.HasGradedOperatorLimit (N.subst_computed_inputs f) (N₀.subst_computed_inputs f) := by
  by_cases hf : CountablyValued f
  swap
  · have z : ∀ C : MeasureLattice ℝ (M.Sub Unit), funCalc C f = 0 := fun C =>
      (exists_functional_calculus C).choose_spec.2.2.2.2 f hf
    rw [GradingRep.subst_computed_inputs, GradingRep.subst_computed_inputs, z, z]
    exact HasGradedOperatorLimit.graded_operator_limit_zero_zero
  have cl : FunctionalCalculus.Closed2 fun f => m.HasGradedOperatorLimit (N.subst_computed_inputs f) (N₀.subst_computed_inputs f) :=
    { one := by rw [GradingRep.subst_computed_inputs, GradingRep.subst_computed_inputs, funCalc_one, funCalc_one]; exact HasGradedOperatorLimit.one2
      add := fun f g hf hg p q => by simpa only [GradingRep.subst_computed_inputs, funCalc_add hf hg] using p.add q
      mul := fun f g hf hg p q => by simpa only [GradingRep.subst_computed_inputs, funCalc_mul hf hg] using p.mul q
      smul := fun c f hf p => by simpa only [GradingRep.subst_computed_inputs, funCalc_smul c hf] using p.smul c
      lim := fun f g hf hg p lim => HasGradedOperatorLimit.of_tendsto p (fun b => stab_diagonal (h b) f)
        (FunctionalCalculus.rank_sub_tendsto_of_eventually_eq _ hf hg lim) (FunctionalCalculus.rank_sub_tendsto_of_eventually_eq _ hf hg lim) }
  refine cl.all_of_dense_Ici
    ((Measure.countable_meas_level_set_pos (μ := N₀.up.extendedGroupLaw) measurable_id).dense_compl ℝ)
    (fun a ha => HasGradedOperatorLimit.indicator_Ici_of_no_atom h up down2 ?_) hf
  simpa [Set.setOf_eq_eq_singleton] using ha

private theorem HasGradedOperatorLimit.tendsto_graded_image_dist (h : m.HasGradedOperatorLimit φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ValuedLattice.dist2 (m.gradedSubmodule2 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ValuedLattice.dist2 (L := M.Sub Unit) ((m.gradedSubmodule2 k S).mapEnd (m.gradedOperator k φ))
      (S₀.mapEnd φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun k => (ValuedLattice.valDist_triangle _
    ((m.gradedSubmodule2 k S).mapEnd φ₀) _).trans (add_le_add (FiniteRankModel.dist_images_le_rank_sub _ _ _)
    (FunctionalCalculus.dist_images_le_rank_sub _ _ _))) ?_
  simpa using (h.2.const_mul 2).add hS

theorem HasGradedFiltrationLimit.scaleParameter {u u₀ : (Compatibility M)ˣ} (h : m.HasGradedOperatorLimit u.1 u₀.1) (h' : m.HasGradedOperatorLimit u⁻¹.1 u₀⁻¹.1)
    (hx : m.HasGradedFiltrationLimit x x₀) :
    m.HasGradedFiltrationLimit (unitAction2 u • x) (unitAction2 u₀ • x₀) := fun a => by
  simp only [unitAction_step2]
  refine (h.tendsto_graded_image_dist (hx a)).congr fun k => ?_
  rw [graded_submodule_eq_integer_graded, graded_operator_eq_integer_graded, FunctionalCalculus.associatedGraded_map_unit (stab_upper_tail h.1 k) (stab_upper_tail h'.1 k)]
  try rfl

theorem is_eigen_of_graded_limits (h : m.HasGradedOperatorLimit φ φ₀) (hx : m.HasGradedFiltrationLimit x x₀) (hy : m.HasGradedFiltrationLimit y y₀)
    (s : IsEigen φ x y c) :
    IsEigen φ₀ x₀ y₀ c := fun a =>
  ValuedLattice.le_of_tendsto_of_le (h.tendsto_graded_image_dist (hx a)) (hy (a - c)) (.of_forall fun k =>
    (FunctionalCalculus.map_graded_submodule_le (stab_upper_tail h.1 k) _).trans (graded_submodule_mono (s a)))

theorem controlled_approx_of_graded_limits (hx : m.HasGradedFiltrationLimit x x₀) (hy : m.HasGradedFiltrationLimit y y₀) (s : ControlledApprox x y c) : ControlledApprox x₀ y₀ c :=
  ⟨fun a => ValuedLattice.le_of_tendsto_of_le (hx a) (hy (a - c)) (.of_forall fun _ => graded_submodule_mono (s.1 a)),
    fun a => ValuedLattice.le_of_tendsto_of_le (hy a) (hx (a - c)) (.of_forall fun _ => graded_submodule_mono (s.2 a))⟩
end GradingRep

end AuxiliaryTheory.CoordinateModels
