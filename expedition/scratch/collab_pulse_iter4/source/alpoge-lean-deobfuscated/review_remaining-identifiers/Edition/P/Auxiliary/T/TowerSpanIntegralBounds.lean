/- Reading edition
Proves membership, boundedness, antitonicity and scaling of tower spans, integrability of
related shift-overlap and growth functions, and sandwiches a functional between their
integrals.
-/

module
public import P.Auxiliary.U.UpperRayLimitsOfTruncatedScaledSubspaces
import P.Auxiliary.G.GaussianHingeScalingAndTails
import P.Auxiliary.I.IntegratedShiftOverlapVolumeBound
import P.Auxiliary.G.GrowthRateBoundsForSpannedSubobjects
import P.Auxiliary.L.LatticeVolumeLimits
import P.Auxiliary.B.BoundedSpanGrowthEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
open GaussianTail Closed2

theorem GaussianTail.integrable_shifted_step_sub (d β : ℝ) :
    Integrable fun b => scaledGaussianTail d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have hI : ∀ a c : ℝ, Integrable ((Set.Ico a c).indicator fun _ => (1 : ℝ)) := fun a c =>
    (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).integrableOn_Icc (μ := volume) (a := a) (b := c)).mono_set
      Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  refine (((integrable_centered_gaussianTail d).comp_sub_right β).add ((hI 0 β).sub (hI β 0))).congr
    (Eventually.of_forall fun b => ?_)
  rcases lt_or_ge b 0 with h0 | h0 <;> rcases lt_or_ge b β with hb | hb <;>
    simp [sub_neg, h0, hb, not_le_of_gt, not_lt_of_ge]
  all_goals ring

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : Functional N}

namespace Realization
variable (R : Realization Q f) (hQ : ChainClosure Q) (hf : IsAdmissibleFunctional Q f) (hp : SatisfiesHingeLaw Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme N ρ κ} (hs : s.IsStandard Q)
include hQ hf hp hs

theorem spanStep_mem (b : ℝ) : R.towerSpan s b ∈ R.T.C ρ :=
  matrixSpan_mem_closed s.v fun i => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1.1

theorem spanStep_le_pow (b : ℝ) : R.towerSpan s b ≤ R.T.o.pow ρ :=
  span_le_origin_pow fun i => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1

theorem antitone_shifted_span : Antitone (R.towerSpan s) := fun _ _ h =>
  Valuation3.shift_span_mono s.v fun i => R.antitone_upper_ray hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem spanStep_scale {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.towerSpan (s.rescaleTime ξ) b = R.towerSpan s (b / ξ) := by
  refine congrArg (SubmoduleModel.Sub.columnImageSpan s.v) (funext fun i => ?_)
  rw [← R.upper_ray_scale hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']; rfl

theorem integrable_of_sandwich {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.shiftOverlap (R.towerSpan s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  set st : ℝ → ℝ := fun b => if b < 0 then 1 else 0
  set t : κ → ℝ → ℝ := fun i b => scaledGaussianTail (s.x i).norm (b - s.β i)
  have hRayGrowthRate : ∀ i b, R.T.growthRate (R.upperRay (s.x i) (b - s.β i)) = t i b := fun i b =>
    (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).2
  have pure : ∀ b i, R.T.isIntegralSaturated (R.upperRay (s.x i) (b - s.β i)) := fun b i => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1
  have lo : ∀ b, ∑ j, t (c j) b ≤ g b := fun b => by
    simpa only [hRayGrowthRate] using (sum_growthRate_le_shiftOverlap (pure b) hc hφ).trans (low b)
  have hi : ∀ b, g b ≤ ∑ i, t i b := fun b => by
    simpa only [hRayGrowthRate] using (high b).trans (growthRate_saturate_span_le_sum (pure b))
  have card : ∀ b, g b ≤ Fintype.card ρ := fun b => (high b).trans <| by
    simpa only [Valuation3.growthRate_saturation_base] using Valuation3.growthRate_saturation_mono (R.spanStep_mem hQ hf hp hs b) base_pow_mem_closed le_rfl
      (R.spanStep_le_pow hQ hf hp hs b)
  have bound : Integrable fun b => ∑ j, |t (c j) b - st b| + ∑ i, |t i b - st b| :=
    (integrable_finsetSum _ fun j _ => (integrable_shifted_step_sub _ _).abs).add
      (integrable_finsetSum _ fun i _ => (integrable_shifted_step_sub _ _).abs)
  refine bound.mono' ((anti.measurable.sub (antitone_neg_indicator (Nat.cast_nonneg _)).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun b => ?_)
  have h₁ := Finset.abs_sum_le_sum_abs (fun j => t (c j) b - st b) Finset.univ
  have h₂ := Finset.abs_sum_le_sum_abs (fun i => t i b - st b) Finset.univ
  have h₃ : 0 ≤ ∑ i, |t i b - st b| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  by_cases hb : b < 0 <;> simp only [st, hb, ↓reduceIte, mul_one, mul_zero, sub_zero] at h₁ h₂ ⊢ <;>
    constructor <;> linarith [lo b, hi b, card b, abs_le.1 h₁, abs_le.1 h₂]

theorem antitone_saturation_spanStep : Antitone fun b => R.T.hom_isSaturated (R.towerSpan s b) := fun _ _ h =>
  saturate_mono (R.spanStep_mem hQ hf hp hs _) (R.spanStep_mem hQ hf hp hs _) (R.spanStep_le_pow hQ hf hp hs _) (R.antitone_shifted_span hQ hf hp hs h)

theorem integrable_growthRate_sub :
    Integrable fun b => R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_of_sandwich hQ hf hp hs (fun _ _ h => Valuation3.growthRate_saturation_mono (R.spanStep_mem hQ hf hp hs _)
    (R.spanStep_mem hQ hf hp hs _) (R.spanStep_le_pow hQ hf hp hs _) (R.antitone_shifted_span hQ hf hp hs h)) one_pos
    (fun b => shiftOverlap_div_le_growthRate (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_shiftOverlap_sub {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_of_sandwich hQ hf hp hs (fun _ _ h => div_le_div_of_nonneg_right
    (Valuation3.shiftOverlap_mono (R.spanStep_le_pow hQ hf hp hs _) (R.antitone_shifted_span hQ hf hp hs h) φ) hφ.le) hφ (fun _ => le_rfl)
    fun b => shiftOverlap_div_le_growthRate (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b) hφ

private theorem tensorPow_towerSpan_le (b : ℝ) :
    R.T.scale2 (-b) (R.towerSpan s b) ≤ SubmoduleModel.Sub.columnImageSpan s.v fun i => R.T.scale2 (-s.β i) (R.U (s.x i)) := by
  have mem : ∀ i, R.upperRay (s.x i) (b - s.β i) ∈ R.T.C Unit := fun i => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1.1
  rw [Realization.towerSpan, shift_matrixSpan _ _ mem]
  refine Valuation3.shift_span_mono s.v fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, shift_add5 _ _ (mem i),
    shift_le_shift_iff _ (R.T.tensorPow_mem _ _ (mem i)) (R.mem _ (hs.1 i))]
  exact (R.isClosedLUB_shifted_upper_rays hQ hf hp (hs.1 i)).2.1 _ ⟨b - s.β i, rfl⟩

private theorem span_tensorPow_mem : SubmoduleModel.Sub.columnImageSpan s.v (fun i => R.T.scale2 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ := by
  have hC := matrixSpan_mem_closed s.v fun i => R.T.tensorPow_mem (-s.β i) _ (R.mem _ (hs.1 i))
  exact mem_lattice_of_join_volume_lower hC fun φ => integral_shiftOverlap_le_volume (joinShiftedUnit_mem_lattice φ hC) (R.spanStep_mem hQ hf hp hs)
    (R.spanStep_le_pow hQ hf hp hs) (R.antitone_shifted_span hQ hf hp hs)
    (fun b => (R.tensorPow_towerSpan_le hQ hf hp hs b).trans (height_le_append_identity φ _)) one_pos (R.integrable_shiftOverlap_sub hQ hf hp hs one_pos)

theorem integral_shiftOverlap_sub_le {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s :=
  R.value s hs ▸ integral_shiftOverlap_le_volume (R.span_tensorPow_mem hQ hf hp hs) (R.spanStep_mem hQ hf hp hs) (R.spanStep_le_pow hQ hf hp hs)
    (R.antitone_shifted_span hQ hf hp hs) (R.tensorPow_towerSpan_le hQ hf hp hs) hφ (R.integrable_shiftOverlap_sub hQ hf hp hs hφ)

theorem le_integral_growthRate :
    f s ≤ ∫ b, (R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hS := fun b => saturation_and_growth_limit (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b)
  obtain ⟨n, hnMem, hn, hVolumeEq⟩ := Closed2.exists_lub_volume_eq_integral (fun b => (hS b).1) (R.antitone_saturation_spanStep hQ hf hp hs)
    (R.integrable_growthRate_sub hQ hf hp hs)
  have hnMemC : n ∈ R.T.C ρ := hn.1
  have up : ∀ {X : R.T.Sub ρ}, X ∈ R.T.C ρ → ∀ t, R.T.scale2 (-t) X ≤ n ↔ X ≤ R.T.scale2 t n := fun hX t => by
    rw [← shift_le_shift_iff (-t) hX (R.T.tensorPow_mem t n hnMemC), ← shift_add5 _ _ hnMemC, neg_add_cancel, shift_zero hnMemC]
  rw [← R.value s hs, ← hVolumeEq]
  refine RelShift.volume_mono hnMem (R.span_tensorPow_mem hQ hf hp hs) (Finset.sup_le fun i _ => ?_)
  have hMemCUnit : ∀ b, R.upperRay (s.x i) b ∈ R.T.C Unit := fun b => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) b).1.1
  have hMapVectorMem : ∀ {V}, V ∈ R.T.C Unit → SubmoduleModel.Sub.mapVector (fun j => s.v j i) V ∈ R.T.C ρ := fun h => R.T.mapMem _ _ h
  rw [← tensorPow_mapVector _ _ (R.mem _ (hs.1 i))]
  refine (up (hMapVectorMem (R.mem _ (hs.1 i))) _).2 (mapVector_le_of_closedLUB hMemCUnit (R.isClosedLUB_shifted_upper_rays hQ hf hp (hs.1 i)) _
    (R.T.tensorPow_mem _ n hnMemC) fun b => (up (R.T.tensorPow_mem _ _ (hMapVectorMem (hMemCUnit b))) _).1 ?_)
  rw [← shift_add5 _ _ (hMapVectorMem (hMemCUnit b)), show -s.β i + -b = -(b + s.β i) by ring]
  refine le_trans ((shift_le_shift_iff _ (hMapVectorMem (hMemCUnit b)) (hS _).1.1).2 (le_trans ?_ (hS _).2.1)) (hn.2.1 _ ⟨b + s.β i, rfl⟩)
  have := Valuation3.mapVector_le_columnSpan s.v (fun k => R.upperRay (s.x k) (b + s.β i - s.β k)) i
  simp only [add_sub_cancel_right] at this
  exact this
end Realization

end AuxiliaryTheory
