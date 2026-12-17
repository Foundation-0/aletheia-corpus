/- Reading edition
Combines integrability and pairing bounds for realised tower spans to show that a
realization of an imported model under a chain-closed predicate yields a degree-compatible
module system model.
-/

module
public import P.Auxiliary.U.UpperRayLimitsOfTruncatedScaledSubspaces
import P.Auxiliary.T.TowerSpanIntegralBounds
import P.Auxiliary.G.GrowthRateBoundsForSpannedSubobjects
import P.Auxiliary.G.GaussianHingeIntegralLemmas
import P.Auxiliary.F.FiltrationsFromDistributionTails

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}

namespace Realization
variable (R : Realization Q f)
variable (hQ : ChainClosure Q) (hf : IsAdmissibleFunctional Q f) (hp : SatisfiesHingeLaw Q f) {x : PartitionPath N}
include hQ hf hp
theorem integrable_and_bounds_scaled_scheme {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ) (hs : s.IsStandard Q) :
    Integrable (fun b => R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.shiftOverlap (R.towerSpan s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.rescaleTime ξ) ∧
      f (s.rescaleTime ξ) ≤ ξ * ∫ b, (R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_growthRate_sub hQ hf hp hs, fun φ ξ hφ hξ => ?_⟩
  have hScaledQ : (s.rescaleTime ξ).IsStandard Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub : ∀ g : ℝ → ℝ, ∫ b, g (b / ξ) = ξ * ∫ b, g b := fun g => by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have lo := R.integral_shiftOverlap_sub_le hQ hf hp hScaledQ hφ
  have up := R.le_integral_growthRate hQ hf hp hScaledQ
  simp only [R.spanStep_scale hQ hf hp hs hξ, ← sub, div_lt_iff₀ hξ, zero_mul] at lo up ⊢
  exact ⟨R.integrable_shiftOverlap_sub hQ hf hp hs hφ, lo, up⟩
end Realization

namespace Realization
variable (R : Realization Q J) (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : PathScheme N ρ κ} {x : PartitionPath N}
include hQ h
variable (r : R.T.ReductionData6 ℚ)

private theorem scheme_span_isIntegralSaturated (hs : s.IsStandard Q) (b : ℝ) : R.T.isIntegralSaturated (R.towerSpan s b) := by
  have hf := h.functional_axioms
  have hp := h.pair
  have hx : ∀ o : Option κ, Q (o.elim PartitionPath.zeroPath s.x) := fun o => by cases o <;> simp [hQ.zero,
      hs.1]
  have hom : ∀ c, 0 < c → ∀ φ, 0 ≤ φ → R.T.shiftOverlap (R.towerSpan s b) (c * φ) = c * R.T.shiftOverlap (R.towerSpan s b) φ :=
    fun c hc φ hφ => by
    have e := R.ray_span_shift_overlap_scale hQ hf hp (fun o => o.elim PartitionPath.zeroPath s.x)
      (fun o => (o.elim PartitionPath.zeroPath s.x).rescaleTime c) hx (fun o => hQ.scale (hx o) hc)
      ⟨none, rfl, PartitionPath.scale_zero2 hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ hBeta
        rw [← h.scale ⟨v, fun i => (a i).elim PartitionPath.zeroPath s.x |>.rescaleTime (ξ i), β⟩ c hc
          ⟨fun i => hQ.scale (hx _) (hξ i), hBeta⟩]
        simp only [PathScheme.rescaleTime, PartitionPath.scale_scale, mul_comm])
      s.v some (fun i => b - s.β i) hφ
    simp only [Option.elim_some, fun i β => R.upper_ray_scale hQ hf hp (hs.1 i) hc β] at e
    exact e
  refine (Closed2.saturated_iff_growth_eq_mul (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b)).2 fun φ hφ => ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]; rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem scheme_value_eq_integral_growthRate (hs : s.IsStandard Q) :
    J s = ∫ b, (R.T.growthRate (R.towerSpan s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.integrable_and_bounds_scaled_scheme hQ h.functional_axioms h.pair s hs).2 1
  refine le_antisymm ?_ (Valuation3.le_of_mul_sub_const_le_mul (C := Fintype.card ρ * 1) fun ξ hξ => ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b => GaussianTail.saturate_eq_self (R.scheme_span_isIntegralSaturated hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, Closed2.shiftOverlap, Closed2.growthRate] using (hb ξ one_pos hξ).2.1

private theorem isFiltration_upperRay_image (hx : Q x) : IsFiltration (L := r.M.Sub Unit) fun b => r.ρ (R.upperRay x b) := by
  have hm : Measurable fun z : ℝ => x.norm * z := measurable_id.const_mul _
  refine MeasureFiltrations.isFiltration_of_measure_tail (fun a b hab => r.ρ.monotone (R.antitone_upper_ray hQ h.functional_axioms h.pair hx hab))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun a => ?_) ?_
  · show MemLp id 2 _
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
      MemLp id 2 _).const_mul x.norm
  · have hr := R.upper_ray_saturated_and_growth hQ h.functional_axioms h.pair hx a
    rw [map_measureReal_apply hm measurableSet_Ici]
    exact (r.dimEq _ hr.1.1 hr.1.2.1).trans hr.2
  · exact r.mass.trans probReal_univ.symm

end Realization

theorem Realization.exists_measurable_rep (R : Realization Q J) (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) :
    ∃ (M : FiniteRankModel.{0} ℚ) (F : PartitionPath N → M.F), DegreeCompatible Q J M F := by
  classical
  have hf := h.functional_axioms
  have hp := h.pair
  obtain ⟨r⟩ := Closed2.nonempty_rational_reduction R.T (R.is_trivial_scaling hQ h)
  let F : PartitionPath N → r.M.F := fun x => if hx : Q x then Filtration2.of_dist_le2 _ (R.isFiltration_upperRay_image hQ h r hx) else 0
  refine ⟨r.M, F, r.mass, Filtration2.ext (funext fun b => ?_), ?_⟩
  · simp only [F, hQ.zero, dite_true, R.upper_ray_top_path hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.reduce_origin_pow_eq_top.ge.trans (r.ρ.monotone fun y hy => SubmoduleModel.Sub.mem_step_iff_fixed.1 hy ()))
    · exact CompleteValuedLattice.eq_bot_of_val_nonpos ((r.dimEq _ Closed2.saturated_bot_growth_rate.1.1 Closed2.saturated_bot_growth_rate.1.2.1).trans Closed2.saturated_bot_growth_rate.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.scheme_value_eq_integral_growthRate hQ h hs]
    simp only [integratedColumnDimension, Finite.of_fintype ρ, ↓reduceDIte]
    congr! 3 with b
    rw [← r.dimEq _ (R.spanStep_mem hQ hf hp hs b) (R.spanStep_le_pow hQ hf hp hs b), Realization.towerSpan,
      r.reduce_matrix_span s.v fun i => (R.upper_ray_saturated_and_growth hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, dite_true, columnSpan, SubmoduleModel.Sub.columnImageSpan, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem IsPartitionModel.exists_measurable_rep (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) :
    ∃ (M : FiniteRankModel.{0} ℚ) (F : PartitionPath N → M.F), DegreeCompatible Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.approxClosure (stepSet Q F) ι = Set.univ := by
  obtain ⟨R⟩ := nonempty_realization hQ h h.nestedBound_self
  obtain ⟨M, F, hR⟩ := R.exists_measurable_rep hQ h
  exact DegreeCompatible.exists_restricted_action hR hQ h

end AuxiliaryTheory
