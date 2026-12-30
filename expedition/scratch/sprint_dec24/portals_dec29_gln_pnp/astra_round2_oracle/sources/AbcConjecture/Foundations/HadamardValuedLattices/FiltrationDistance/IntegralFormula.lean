module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AbcFoundations.FilDistance
open ValLat Fil
variable {L : Type*} [RkLat L]

theorem law2_Ici_Iio (x y : Fil L) (a b : ℝ) :
    law2 x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := law2 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, jointLaw_Ici_prod_univ, jointLaw_Ici_prod_Ici] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_rel (x y : Fil L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => ValLat.val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    ValLat.val_mono (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem lintegral_rel (x y : Fil L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂law2 x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := law2 x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← law2_Ici_Iio]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem memLp_sub (x y : Fil L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (law2 x y) :=
  (memLp_fst x y).sub (memLp_snd x y)

theorem integrable_excess (x y : Fil L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (law2 x y) :=
  (((memLp_sub x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_excess (x y : Fil L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂law2 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂law2 x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_excess x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_rel (x y : Fil L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_rel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => rel_nonneg _ _), lintegral_rel, ← ofReal_integral_excess]
  exact ENNReal.ofReal_lt_top

theorem ell_nonneg (x y : Fil L) (r : ℝ) : 0 ≤ ell x y r := integral_nonneg fun _ => rel_nonneg _ _

theorem ofReal_ell (x y : Fil L) (r : ℝ) :
    ENNReal.ofReal (ell x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel x y r) (.of_forall fun _ => rel_nonneg _ _)

theorem ell_eq (x y : Fil L) (r : ℝ) : ell x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂law2 x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (ell_nonneg x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [ofReal_ell, lintegral_rel]
  exact (ofReal_integral_excess x y r).symm

theorem antitone_ell (x y : Fil L) : Antitone (ell x y) := fun r r' h =>
  integral_mono (integrable_rel x y r') (integrable_rel x y r) fun a =>
    rel_anti_right _ (y.anti (sub_le_sub_left h a))

theorem lintegral_excess (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_posPart_sq (x y : Fil L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (law2 x y) :=
  (memLp_sub x y).pos_part.integrable_sq.div_const 2

theorem lintegral_ell (x y : Fil L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (ell x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂law2 x y) := by
  simp only [ofReal_ell, lintegral_rel]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_posPart_sq x y) (.of_forall fun p => by positivity)]
  simp only [lintegral_excess]

theorem integrableOn_ell (x y : Fil L) : IntegrableOn (ell x y) (Ioi 0) := by
  refine ⟨(antitone_ell x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (ell_nonneg x y)), lintegral_ell]
  exact ENNReal.ofReal_lt_top

theorem integral_ell (x y : Fil L) :
    ∫ r in Ioi (0:ℝ), ell x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂law2 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (ell_nonneg x y)) (integral_nonneg fun p => by positivity),
    ← lintegral_ell, ofReal_integral_eq_lintegral_ofReal (integrableOn_ell x y) (.of_forall (ell_nonneg x y))]

theorem filtrationDist_sq_eq_ell (x y : Fil L) :
    filtrationDist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), ell x y r) + ∫ r in Ioi (0:ℝ), ell y x r) := by
  rw [filtrationDist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (ell_nonneg _ _ _) (ell_nonneg _ _ _))),
    integral_add (integrableOn_ell x y) (integrableOn_ell y x)]

theorem filtrationDist_sq (x y : Fil L) : filtrationDist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂law2 x y := by
  have int := integrable_posPart_sq y x
  rw [jointLaw_swap x y] at int
  have int' : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (law2 x y) := int.comp_measurable measurable_swap
  rw [filtrationDist_sq_eq_ell, integral_ell, integral_ell, jointLaw_swap x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_posPart_sq x y) int', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end AbcFoundations.FilDistance
