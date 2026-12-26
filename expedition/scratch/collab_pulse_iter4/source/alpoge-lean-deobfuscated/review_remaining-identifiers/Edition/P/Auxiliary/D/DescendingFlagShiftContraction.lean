/- Reading edition
Defines shifts of filtrations along a descending flag, computes their first moments and
additive gluing, proves the graded embedding and shifts are distance nonincreasing, and
approximates any filtration by small shifted pieces.
-/

module
public import P.Auxiliary.G.GradedFamilyClosureAndIndependence
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.I.IntegratedStepDimensionMonotonicity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub MetricCone

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]
namespace DescendingFlag
variable (C : M.DescendingFlag)

theorem rank_glue_eq_sum (S : Fin C.n → M.Sub ι) :
    size2 (M := C.inducedMap) (C.gradedFamily S) = ∑ j, (size2 (S j ⊓ C.up ι j) - size2 (S j ⊓ C.low ι j)) := by
  simp only [measure_graded_family, measure_interval_projection_sub_low]

theorem rank_glue_sub_le {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    size2 (M := C.inducedMap) (C.gradedFamily S) - size2 (M := C.inducedMap) (C.gradedFamily S') ≤ ∑ j, (size2 (S j) - size2 (S' j)) := by
  rw [rank_glue_eq_sum, rank_glue_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := dim_sup_add_dim_inf (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [dim_strictMono.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    dim_strictMono.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem glue_steps_antitone (c : Fin C.n → ℝ) (y : M.F) :
    IsFiltration (L := C.inducedMap.Sub Unit) fun a => C.gradedFamily fun j => y.step (a + c j) := by
  refine Filtration2.isFiltration_of_val_bounds (fun j => y.translate2 (-c j)) (fun a b hab => C.graded_family_le_of_projection_le fun j =>
    C.cell_mono_ae j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [Filtration2.step_translate, sub_neg_eq_add, val_eq_dim]
  · exact C.rank_glue_sub_le fun j => y.anti (by linarith)
  · simpa [C.graded_family_eq_bot (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, dim_bot] using
      C.rank_glue_sub_le (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.graded_family_eq_top (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, AuxiliaryTheory.mass2,
      val_eq_dim] using
      C.rank_glue_sub_le (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def shift2 (c : Fin C.n → ℝ) (y : M.F) : C.inducedMap.F := Filtration2.of_dist_le2 _ (C.glue_steps_antitone c y)
theorem step_shiftedGlue (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.shift2 c y).step a = C.gradedFamily fun j => y.step (a + c j) := rfl
theorem step_embed (y : M.F) (a : ℝ) : (C.gradedFiltration y).step a = C.gradedMap Unit (y.step a) := rfl
theorem zero_eq_flag_filtration (y : M.F) : C.shift2 0 y = C.gradedFiltration y := Filtration2.ext (funext fun a => by
  simp only [step_shiftedGlue, step_embed, graded_eq_constant_family, Pi.zero_apply, add_zero])
theorem embed_smul (t : ℝ≥0) (y : M.F) : C.gradedFiltration (t • y) = t • C.gradedFiltration y :=
  Filtration2.map_smul2 _ _ _ t y
theorem degree_embed (y : M.F) : (C.gradedFiltration y).mean2 = y.mean2 := Filtration2.degree_map2 _ _ _ y
theorem embed_extendedGroupLaw (y : M.F) : (C.gradedFiltration y).extendedGroupLaw = y.extendedGroupLaw := Filtration2.distribution_map _ _ _ y
theorem norm_embed (y : M.F) : norm2 (C.gradedFiltration y) = norm2 y := (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1
  (by rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, embed_extendedGroupLaw])
theorem dist_embed_le (y y' : M.F) : dist (C.gradedFiltration y) (C.gradedFiltration y') ≤ dist y y' :=
  ((Filtration2.lipschitz_map _ _ _).dist_le_mul y y').trans (by simp)

def meanShiftOffset (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (size2 (C.up Unit j) - size2 (C.low Unit j))

private theorem mass_eq_sum_gram_diff (c : Fin C.n → ℝ) (y : M.F) : (C.shift2 c y).mean2 = ∑ j,
    (pairing2 (Filtration2.indicator2 (C.c j.castSucc)) (y.translate2 (-c j)) - pairing2 (Filtration2.indicator2 (C.c j.succ)) (y.translate2 (-c j))) := by
  have hm : AuxiliaryTheory.mass2 (C.inducedMap.Sub Unit) = ∑ j : Fin C.n, (size2 (C.c j.castSucc) - size2 (C.c j.succ)) := by
    rw [AuxiliaryTheory.mass2, val_eq_dim, ← C.graded_family_eq_top (S := fun _ => ⊤) fun _ => le_top, rank_glue_eq_sum]
    simp only [top_inf_eq, up, low, pow_unit]
  have i := fun U j => Filtration2.integrable_centered_val_inf_step (L := M.Sub Unit) U (y.translate2 (-c j))
  simp only [Filtration2.inner_indicator_eq_integral]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    Filtration2.firstMoment_eq_integral_val_step]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [step_shiftedGlue, val_eq_dim, rank_glue_eq_sum, hm, Filtration2.step_translate, sub_neg_eq_add, up, low,
      pow_unit, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem degree_shiftedGlue (c : Fin C.n → ℝ) (y : M.F) : (C.shift2 c y).mean2 = y.mean2 - C.meanShiftOffset c := by
  have t₁ := Fin.sum_univ_castSucc fun i => pairing2 (Filtration2.indicator2 (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => pairing2 (Filtration2.indicator2 (C.c i)) y
  simp only [C.last, C.first, Filtration2.indicator_bot, gram_zero_left4, Filtration2.indicator_top, Filtration2.inner_const_left, one_mul,
    add_zero] at t₁ t₂
  simp only [mass_eq_sum_gram_diff, Filtration2.inner_translate_right, Filtration2.degree_indicator, meanShiftOffset, up, low, pow_unit, val_eq_dim, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem shiftedGlue_add_of_inf_le (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.leadingCoefficientSpace j (y.step a) ⊓ C.leadingCoefficientSpace j (z.step b) ≤ C.leadingCoefficientSpace j (y.step a ⊓ z.step b)) :
    C.shift2 c y ⊞₂ C.shift2 c' z = C.shift2 (c + c') (y ⊞₂ z) := by
  refine Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) (le_of_eq ?_)
  · rw [step_shiftedGlue, step_shiftedGlue, step_shiftedGlue, graded_family_inf]
    refine C.graded_family_le_of_projection_le fun j =>
      (C.cell_mono_ae j ((h j _ _).trans (C.cell_mono_ae j (Filtration2.inf_step_le_box_step_add y z _ _)))).trans_eq ?_
    rw [interval_projection_idempotent, Pi.add_apply, add_add_add_comm]
  · simp only [degree_shiftedGlue, Filtration2.degree_box, meanShiftOffset, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem shiftedGlue_zero_add (c c' : Fin C.n → ℝ) (y : M.F) : C.shift2 c 0 ⊞₂ C.shift2 c' y = C.shift2 (c + c') y := by
  rw [C.shiftedGlue_add_of_inf_le c c' fun j a b => ?_, box_comm, box_zero]
  rw [Filtration2.zero_step]
  split_ifs <;> simp [C.interval_projection_eq_up, C.interval_projection_eq_low, C.interval_projection_le_up, C.low_le_interval_projection]

private def flagMeetDefect (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  size2 (C.leadingCoefficientSpace j S) - size2 (C.leadingCoefficientSpace j S ⊓ C.leadingCoefficientSpace j S')
private theorem flagMeetDefect_nonneg (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.flagMeetDefect j S S' :=
  sub_nonneg.2 (dim_strictMono.monotone inf_le_left)
private theorem rel_gradedFamily_eq_sum_defect (S S' : Fin C.n → M.Sub Unit) :
    ValuedLattice.rel (C.gradedFamily S) (C.gradedFamily S') = ∑ j, C.flagMeetDefect j (S j) (S' j) := by
  rw [ValuedLattice.rel, graded_family_inf, val_eq_dim, val_eq_dim, measure_graded_family, measure_graded_family, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flagMeetDefect, C.interval_projection_eq_self (le_inf (C.low_le_interval_projection j _) (C.low_le_interval_projection j _))
    (inf_le_left.trans (C.interval_projection_le_up j _))]
  ring
private theorem sum_flagMeetDefect_le_rel (S S' : M.Sub Unit) : ∑ j, C.flagMeetDefect j S S' ≤ ValuedLattice.rel S S' := by
  have e := C.rel_gradedFamily_eq_sum_defect (fun _ => S) (fun _ => S')
  rw [← graded_eq_constant_family, ← graded_eq_constant_family] at e
  rw [← e, ValuedLattice.rel, ValuedLattice.rel, val_eq_dim, val_eq_dim, val_eq_dim, val_eq_dim, measure_graded,
    ← C.measure_graded (S ⊓ S')]
  exact sub_le_sub_left (dim_strictMono.monotone (le_inf ((C.gradedMap Unit).mono inf_le_left)
    ((C.gradedMap Unit).mono inf_le_right))) _

private theorem shiftOverlap_flagShift_le (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    Filtration2.shiftOverlap (C.shift2 c y) (C.shift2 c y') r ≤ Filtration2.shiftOverlap y y' r := by
  have hStepMeasurable : ∀ j, Measurable fun b => C.flagMeetDefect j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => dim_strictMono.monotone (C.cell_mono_ae j (y.anti h))).sub
      (Antitone.measurable fun a b h => dim_strictMono.monotone
        (inf_le_inf (C.cell_mono_ae j (y.anti h))
          (C.cell_mono_ae j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.flagMeetDefect j (y.step b) (y'.step (b - r)) := fun j =>
    (Filtration2.integrable_rel y y' r hr).mono' (hStepMeasurable j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.flagMeetDefect_nonneg _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.flagMeetDefect_nonneg i _ _) (Finset.mem_univ j)).trans (C.sum_flagMeetDefect_le_rel _ _)))
  simp only [Filtration2.shiftOverlap, step_shiftedGlue, rel_gradedFamily_eq_sum_defect, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.flagMeetDefect j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (Filtration2.integrable_rel y y' r hr)
      fun b => C.sum_flagMeetDefect_le_rel _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem dist_shiftedGlue_le (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.shift2 c y) (C.shift2 c y') ≤ dist y y' := by
  rw [Filtration2.dist_eq_sqrt_shiftOverlap, Filtration2.dist_eq_sqrt_shiftOverlap]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((Filtration2.integrableOn_pair _ _).add (Filtration2.integrableOn_pair _ _))
    ((Filtration2.integrableOn_pair y y').add (Filtration2.integrableOn_pair y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.shiftOverlap_flagShift_le c y y' hr.le) (C.shiftOverlap_flagShift_le c y' y hr.le)) zero_le_two)

theorem shiftedGlue_eq_zero_of_steps {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.shift2 c z = 0 := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [step_shiftedGlue, Filtration2.zero_step]
  split_ifs with ha
  · exact C.graded_family_eq_top fun j => by rw [up, pow_unit]; exact h j _ (by linarith)
  · exact C.graded_family_eq_bot fun j => by rw [low, pow_unit]; exact h' j _ (by linarith)

end DescendingFlag

theorem exists_chain_shiftedGlue_norm_le (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.DescendingFlag) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ norm2 (C.shift2 c V) ≤ η := by
  obtain ⟨W, fin, steps, hStepsSpec⟩ := V.exists_finite_step_approx hη
  obtain ⟨n, β, mono, top, eq⟩ := Filtration2.exists_finite_step_representation fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.DescendingFlag := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.dist_shiftedGlue_le β V W
    rw [C.shiftedGlue_eq_zero_of_steps h₁ h₂] at this
    exact this.trans hStepsSpec.le

end FiniteRankModel
end AuxiliaryTheory
