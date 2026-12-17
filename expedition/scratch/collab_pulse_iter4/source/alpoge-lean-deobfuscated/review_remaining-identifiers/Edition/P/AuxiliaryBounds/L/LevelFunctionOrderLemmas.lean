/- Reading edition
Collects order lemmas for level functions, including constant lifts of prepended digits,
energy bounds below the upper threshold, existence of comparable lifts, and comparison of
lift steps under nested shifted units.
-/

module

public import P.AuxiliaryBounds.L.LiftStepsAndOrderedLevelTower
import P.AuxiliaryBounds.I.ImportedPlaneHeightOrderTransfer
import P.AuxiliaryBounds.M.MeetOperationOrderMonotonicity
import P.AuxiliaryBounds.L.LiftedShiftedStepWindowTransport
import P.AuxiliaryBounds.W.WindowIndicatorLiftInterpolation
import P.AuxiliaryBounds.L.LevelReductionAndLifting
import P.AuxiliaryBounds.B.BranchWeightsOnZeroTwoThreePoints
import all P.AuxiliaryBounds.P.PrefixPartitionSumsAndGrowthFunctions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.ProjectiveAction
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : DigitFamily W j} {O : GrowthLiftData D η l G} {O' : GrowthLiftData D η' l' G'}

private theorem lift_const_indicator (O : GrowthLiftData D η l G) (h : PrimeCoordinates.WindowBounds p η l)
    (hG : Good D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • prependDigit G E := by
  simpa [Pi.smul_def] using (O.lift_prepend_digit h hG).smul h hG c

private theorem energy_le_upperThreshold_window (h' : PrimeCoordinates.WindowBounds p η' l') (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : energy η' l' μ ≤ (upperThreshold η' l' • windowWeight η l) μ := by
  by_cases hA : μ ∈ joinShiftedUnit η l
  · simp only [Pi.smul_apply, windowWeight, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.energy_le_and_pos_iff μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem toNNReal_le_upperThreshold (h : PrimeCoordinates.WindowBounds p η l) : l.toNNReal ≤ upperThreshold η l :=
  Real.toNNReal_le_toNNReal (by rw [hi2]; nlinarith [h.hEtaPos, h.one_le_l])

variable (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l') (hG : Good D η l j G)
  (hG' : Good D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_lift_ge2 (O : GrowthLiftData D η l G) {q' : DigitFamily W (j + 1)}
    (hq' : O'.Lift (upperThreshold η' l') (energy η' l') q') : ∃ q, O.Lift (upperThreshold η' l') (energy η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := lift_const_indicator O h hG c
  have hx' := lift_const_indicator O' h' hG' c
  have y := (O.lift_smul_up h hG c).symmetric2
  have y' := (O'.lift_smul_up h' hG' c).symmetric2
  have r := (O.lift_smul_up h hG (upperThreshold η' l')).symmetric2
  have r' := (O'.lift_smul_up h' hG' (upperThreshold η' l')).symmetric2
  obtain ⟨q, hq, hqSpec⟩ := shiftedStep_lift_upperThreshold O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, le_of_importedPlaneHeight_le hq'.symmetric2 r' hq.symmetric2.eqv r (le_of_fibre_interp_cut_out
    (fun v => eqv_importedPlaneHeight hx'.symmetric2.eqv y'.eqv v) (fun v => eqv_importedPlaneHeight hx.symmetric2.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => inFixedPolar_importedPlaneHeight hq'.symmetric2 r' _) (fun E => inFixedPolar_importedPlaneHeight hq.symmetric2 r _)
    (fun E => FiniteBound.fibre_interp_six_eq_energy_shifted_step h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => hqSpec (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => pairComponent_mono hx'.symmetric2 y' hx.symmetric2.eqv
      y.eqv ((prepend_digit_mono hG'.symmetric2.eqv (hG'.le_partition_element_bound h') hG.symmetric2.eqv le).smul c)
      ((FiniteBound.up_le_up j.le_succ le).smul c) v)⟩
  exact hx'.fibre_interp_shifted_step_box_of_indep h' hG' (E₁ := fun ω => (E ω).1) hE.of_pair_left _ hE.linear_independent_of_cover _
    (fun v _ => (eqv_importedPlaneHeight hx.symmetric2.eqv y.eqv v).perm_apply_eq_of_fixes_torsion hE.snd) _

theorem le_pointInsertion (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) {G₁ scOne_G_eq q q' : DigitFamily W (j + 1)}
    (hG₁ : Good D η l (j + 1) G₁) (step : IsGrowthSuccessor D η l G G₁ q) (opposite_step_neg_eq : IsGrowthSuccessor D η' l' G' scOne_G_eq q') :
    Le scOne_G_eq G₁ := by
  obtain ⟨O, hOSpec, -, -⟩ := step
  obtain ⟨O', -, hq', hNegEq⟩ := opposite_step_neg_eq
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.one_le_l]
  obtain ⟨q₂, hq₂, le₂⟩ := exists_lift_ge2 h h' hG hG' le O hq'
  have top := hOSpec.smul h hG (upperThreshold η' l')
  have below : Le q' fun E => upperThreshold η' l' • G₁ E := le₂.trans hq'.symmetric2.eqv hq₂.symmetric2 top.symmetric2.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => energy_le_upperThreshold_window h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have hLeScaledG : ∀ n, Le (meet2 W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := equivariantPolarFamily_smul hG₁.symmetric2 (ρ n * upperThreshold η' l')
    have hc : c ≤ ρ n * upperThreshold η' l' := (toNNReal_le_upperThreshold h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : Uniform2 E) => hG₁.meet_smul_eq_smul h hc hE
    refine le_congr_right (meet_le_meet (equivariantPolarFamily_smul hq'.symmetric2 _) hy c
      (O'.lift_meet_smul_energy h' hG' hq' (one_le n)).symmetric2
      ⟨projected_shift_equivariant hy.eqv c, fun E hE => (eq E hE).symm ▸ (equivariantPolarFamily_smul hG₁.symmetric2 c).outputNode E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine le_of_smul_le (Real.toNNReal_pos.2 hl).ne' (le_of_tendsto3 hLeScaledG fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((hNegEq _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.ProjectiveAction
