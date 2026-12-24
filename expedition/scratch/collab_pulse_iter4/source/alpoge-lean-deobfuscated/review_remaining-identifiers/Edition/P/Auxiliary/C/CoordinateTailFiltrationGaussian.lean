/- Reading edition
Studies coordinate submodule cuts in a valued lattice, defines a real tail function
bounded by one with Gaussian exponential estimates, and assembles them into a filtration
whose distributions are probability measures.
-/

module

public import P.Auxiliary.D.DirectionalCutsAndFiniteApproximationPart2
public import P.Analytic.P.PairedImportBundleE
public import P.Auxiliary.V.ValuedLatticeDistanceBasics
public import P.Auxiliary.O.OrderedFiltrationsAndSumDistributions
import P.Auxiliary.A.AsymptoticRelationalDefect

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.IntervalModel2

section len
variable {M : StrictMeasuredSystem.{0} ℚ}

theorem rel_sup_add_rel_inf {A B K : M.toSubmoduleModel.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hA le_sup_left, M.rel_add (le_inf hA hB) inf_le_right (A := B), M.rel_sup_left_comm,
    inf_comm, M.rel_refl]
  ring

theorem rel_sup_le_add2 (A B S : M.toSubmoduleModel.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  simpa using M.rel_sup_le_add A S B S

variable {A B S T : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B)

theorem rel_read_eq (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T := by
  simpa [SubmoduleModel.Sub.pow_unit, hS, hS', hT, hT'] using W.rel_read_eq Unit S T

theorem read_inf_eq (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T := by
  simpa [SubmoduleModel.Sub.pow_unit, hS, hS', hT, hT'] using W.read_inf_eq Unit S T

theorem val_read_eq_rel (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have hB := W.read_lower_eq_bot Unit
  rw [SubmoduleModel.Sub.pow_unit] at hB
  rw [FiniteRankModel.val_eq_dim, FiniteRankModel.size2, ← hB, rel_read_eq W hS hS' le_rfl (hS.trans hS')]

theorem mass_eq_rel (h : B ≤ A) : mass2 (W.N.Sub Unit) = (M.rel A B).toReal := by
  have hA := W.read_upper_eq_top Unit
  rw [SubmoduleModel.Sub.pow_unit] at hA
  rw [AuxiliaryTheory.mass2, ← hA, val_read_eq_rel W h le_rfl]

theorem le_of_read_le (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← rel_read_eq W hS hS' hT hT']; exact W.N.rel_eq_zero_of_le h)

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixRank E E}

section order
variable (ρ : RankRealization r)

theorem base_le_coordinate (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.coordinateSubmodule e b a :=
  (ρ.isGLB_ray_cut _ _ _ _).2 fun _ ⟨_, _, hX⟩ => hX ▸ le_sup_right

theorem coordinate_le_scaled_sup_base (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.coordinateSubmodule e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.isGLB_ray_cut _ _ _ _).1 ⟨y, hy, by simp [upperRay]⟩

theorem coordinate_le_const_sup_base (e : E) (b c : ℝ) : ρ.coordinateSubmodule e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using coordinate_le_scaled_sup_base ρ e b c le_rfl

theorem coordinate_le_vector_sup_base (e : E) (b c : ℝ) : ρ.coordinateSubmodule e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using coordinate_le_scaled_sup_base ρ e b (c + b) zero_le_one

theorem coordinate_mono (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.coordinateSubmodule e b ⟨0, c⟩ ≤ ρ.coordinateSubmodule e b' ⟨0, c'⟩ :=
  ρ.ray_cut_mono_height_antitone_slope _ _ hc hb

theorem coordinate_pos_smul (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) :
    ρ.coordinateSubmodule (y • e) (y * b) ⟨0, c⟩ = ρ.coordinateSubmodule e b ⟨0, c⟩ := by
  refine (ρ.isGLB_ray_cut _ _ _ _).unique ?_
  convert ρ.isGLB_ray_cut ⟨0, 0⟩ (upperRay 0 e) c b using 1
  ext X
  simp only [Set.mem_ofPred_eq, upperRay, zero_add, smul_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne', ← mul_assoc, div_mul_cancel₀ _ hy.ne']

def coordinateTail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem coordinate_tail_nonneg (e : E) (b : ℝ) : 0 ≤ coordinateTail ρ e b :=
  ENNReal.toReal_nonneg

abbrev UnitIntervalModel : Type 1 := IntervalDimensionModel ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : IsGaussianRank r) (ρ : RankRealization r)
include h

theorem rel_vector_sup_base (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_left, ρ.rel_U_K_eq_one, h.one_eq_exp, sub_zero, sub_zero]

theorem rel_unit_interval_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by
  simpa using rel_vector_sup_base h ρ 0 0

theorem nonempty_unit_interval_model : Nonempty (UnitIntervalModel ρ) :=
  nonempty_interval_dimension_model ρ.M _ _ le_sup_right (by rw [rel_unit_interval_eq_one h ρ]; exact ENNReal.one_ne_top)

theorem rel_coordinate_submodule_ne_top (e : E) (b c : ℝ) : ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.rel_mono_left (coordinate_le_const_sup_base ρ e b c) _)
  rw [rel_vector_sup_base h ρ]
  exact ENNReal.ofReal_ne_top

theorem ofReal_coordinate_tail (e : E) (b : ℝ) :
    ENNReal.ofReal (coordinateTail ρ e b) = ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_coordinate_submodule_ne_top h ρ e b 0)

theorem coordinate_tail_antitone (e : E) : Antitone (coordinateTail ρ e) := by
  exact fun _ _ hb => ENNReal.toReal_mono (rel_coordinate_submodule_ne_top h ρ e _ 0)
    (ρ.M.rel_mono_left (coordinate_mono ρ e le_rfl hb) _)

theorem coordinate_tail_le_one (e : E) (b : ℝ) : coordinateTail ρ e b ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    ((ρ.M.rel_mono_left (coordinate_le_const_sup_base ρ e b 0) _).trans (rel_unit_interval_eq_one h ρ).le)
  simpa [coordinateTail] using this

theorem coordinate_mass_le_exp (e : E) (b : ℝ) : coordinateTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have hp := coordinate_le_vector_sup_base ρ e b (-b)
  rw [neg_add_cancel] at hp
  refine le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ρ.M.rel_mono_left hp _).trans (rel_vector_sup_base h ρ e (-b)).le)) ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]

private theorem opposite_tail_sum_eq (e : E) (b b' : ℝ) : coordinateTail ρ e b + coordinateTail ρ (-e) b' =
    (ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩ ⊔ ρ.coordinateSubmodule (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  unfold coordinateTail
  rw [rel_sup_add_rel_inf (base_le_coordinate ρ e b _) (base_le_coordinate ρ (-e) b' _),
    ENNReal.toReal_add (rel_coordinate_submodule_ne_top h ρ e b 0) (rel_coordinate_submodule_ne_top h ρ _ _ 0)]

theorem one_le_opposite_tail_sum (e : E) (b : ℝ) : 1 ≤ coordinateTail ρ e b + coordinateTail ρ (-e) (-b) := by
  rw [opposite_tail_sum_eq h ρ, h.coordinate_submodule_sup ρ, rel_unit_interval_eq_one h ρ, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_coordinate_submodule_ne_top h ρ e b 0) (ρ.M.rel_mono_left inf_le_left _)),
    ENNReal.toReal_one]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem separated_tail_sum_le_one (e : E) {b b' : ℝ} (hb : b' < b) : coordinateTail ρ e b + coordinateTail ρ (-e) (-b') ≤ 1 := by
  have hi : ρ.coordinateSubmodule e b ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.inf_opposite_cut_sups_le_base ρ e hb (fun _ : Unit => ⟨0, 0⟩) fun _ : Unit => ⟨0, 0⟩
  rw [opposite_tail_sum_eq h ρ, ρ.M.rel_eq_zero_of_le hi, add_zero]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((ρ.M.rel_mono_left (sup_le
    (coordinate_le_const_sup_base ρ e b 0) (coordinate_le_const_sup_base ρ _ _ 0)) _).trans_eq (rel_unit_interval_eq_one h ρ) |>.trans
    ENNReal.ofReal_one.ge)

theorem one_sub_tail_le_exp (e : E) (b : ℝ) : 1 - coordinateTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have := coordinate_mass_le_exp h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at this
  linarith [one_le_opposite_tail_sum h ρ e b]

variable {ρ} (W : UnitIntervalModel ρ)

theorem unit_interval_mass_eq_one : mass2 (W.N.Sub Unit) = 1 := by
  simp [mass_eq_rel W le_sup_right, rel_unit_interval_eq_one h ρ]

omit h in
theorem val_read_coordinate_eq_tail (e : E) (b : ℝ) : val (W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩)) = coordinateTail ρ e b :=
  val_read_eq_rel W (base_le_coordinate ρ e b _) (coordinate_le_const_sup_base ρ e b 0)

omit h in
private theorem read_coordinate_antitone (e : E) : Antitone fun b => W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (coordinate_mono ρ e le_rfl hb)

private theorem read_coordinate_eq_iInf_left (e : E) (b : ℝ) :
    W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.coordinateSubmodule e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb' => read_coordinate_antitone W e hb'.le) ?_
  obtain ⟨S, hS, hS', hSurjEq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.coordinateSubmodule e b' ⟨0, 0⟩))
  rw [SubmoduleModel.Sub.pow_unit] at hS hS'
  rw [← hSurjEq]
  refine (W.read Unit).mono ((ρ.isGLB_ray_cut_of_smaller_slopes h.symmetry2 _ _ _ b).2 ?_)
  rintro _ ⟨b', hb', rfl⟩
  exact le_of_read_le W hS hS' (base_le_coordinate ρ e b' _) (coordinate_le_const_sup_base ρ e b' 0)
    (hSurjEq.trans_le (iInf₂_le b' hb'))

private theorem iSup_read_coordinate_eq_top (e : E) : ⨆ b, W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) = ⊤ := by
  refine CompleteValuedLattice.eq_top_of_mass_le_val (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := one_sub_tail_le_exp h ρ e (Real.log ε - ‖e‖ ^ 2 / 2)
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (val_read_coordinate_eq_tail W e (Real.log ε - ‖e‖ ^ 2 / 2)).symm.trans_le
    (ValuedLattice.val_mono3 (le_iSup (fun b => W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩)) _))
  rw [unit_interval_mass_eq_one h]
  linarith

private theorem iInf_read_coordinate_eq_bot (e : E) : ⨅ b, W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) = ⊥ := by
  refine CompleteValuedLattice.eq_bot_of_val_nonpos2 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := coordinate_mass_le_exp h ρ e (‖e‖ ^ 2 / 2 - Real.log ε)
  rw [neg_sub, ← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (ValuedLattice.val_mono3 (iInf_le (fun b => W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩))
    (‖e‖ ^ 2 / 2 - Real.log ε))).trans_eq (val_read_coordinate_eq_tail W e _)
  linarith

omit h in
private theorem integrableOn_mul_exp_neg (C : ℝ) :
    IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent two_pos).const_mul C)
    (fun a _ => ?_) measurableSet_Ioi
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

private theorem integrableOn_mul_tail_pos (e : E) : IntegrableOn (fun a => a * coordinateTail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (coordinate_tail_antitone h ρ e).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 ≤ a := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha' (coordinate_tail_nonneg ρ e a))]
  exact mul_le_mul_of_nonneg_left (coordinate_mass_le_exp h ρ e a) ha'

private theorem integrableOn_mul_one_sub_tail_neg (e : E) : IntegrableOn (fun a => a * (1 - coordinateTail ρ e a)) (Iio 0) := by
  refine Integrable.mono' (IntegrableOn.comp_neg_Iio (c := 0)
    (by simpa using integrableOn_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2))))
    (measurable_id.mul (measurable_const.sub (coordinate_tail_antitone h ρ e).measurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
  have ha' : a ≤ 0 := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha'
    (sub_nonneg.2 (coordinate_tail_le_one h ρ e a))), neg_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_left (one_sub_tail_le_exp h ρ e a) (neg_nonneg.2 ha')

theorem filtration_props (e : E) : IsFiltration fun b => W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) := by
  exact ⟨read_coordinate_antitone W e, read_coordinate_eq_iInf_left h W e, iSup_read_coordinate_eq_top h W e, iInf_read_coordinate_eq_bot h W e,
    by simp only [val_read_coordinate_eq_tail W]; exact integrableOn_mul_tail_pos h e,
    by simp only [val_read_coordinate_eq_tail W, unit_interval_mass_eq_one h W]; exact integrableOn_mul_one_sub_tail_neg h e⟩

def coordinateFiltration (e : E) : Filtration2 (W.N.Sub Unit) := Filtration2.of_dist_le2 _ (filtration_props h W e)

theorem step_eq_read_coordinate_submodule (e : E) (b : ℝ) : (coordinateFiltration h W e).step b = W.read Unit (ρ.coordinateSubmodule e b ⟨0, 0⟩) := rfl

theorem measure_real_Ici_eq_tail (e : E) (b : ℝ) : (coordinateFiltration h W e).extendedGroupLaw.real (Ici b) = coordinateTail ρ e b :=
  (Filtration2.distribution_Ici _ b).trans (val_read_coordinate_eq_tail W e b)

instance (e : E) : IsProbabilityMeasure (coordinateFiltration h W e).extendedGroupLaw :=
  isProbabilityMeasure_iff_real.2 (by rw [Filtration2.distribution_univ, unit_interval_mass_eq_one h])

instance (ξ η : E) : IsProbabilityMeasure (Filtration2.jointMeasure (coordinateFiltration h W ξ) (coordinateFiltration h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [Filtration2.jointMeasure_univ, unit_interval_mass_eq_one h])

end AuxiliaryTheory.PlanarValuation.IntervalModel2
