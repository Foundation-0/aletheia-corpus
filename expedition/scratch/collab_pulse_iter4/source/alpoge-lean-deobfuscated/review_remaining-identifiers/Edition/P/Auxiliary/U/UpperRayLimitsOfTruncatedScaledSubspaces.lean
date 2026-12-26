/- Reading edition
Defines the upper ray as the limit of antitone truncated scaled subspaces, proving closed
membership, growth via Gaussian tails, scaling and group equivariance, and convergence of
shift overlaps for integer-matrix spans.
-/

module
public import P.Auxiliary.R.RealizationVolumesAndShifts
import P.Auxiliary.G.GaussianHingeScalingAndTails
import P.Auxiliary.B.BlockExpressionsAndShiftOverlapLimits
import P.Auxiliary.G.GaussianHingeRealizationDistances

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}

namespace Realization
variable (R : Realization Q f)
variable (hQ : ChainClosure Q) (hf : IsAdmissibleFunctional Q f) (hp : SatisfiesHingeLaw Q f) {x : PartitionPath N}

include hQ hf hp
private theorem origin_mem_cone : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem ray_approx_mem_closed (hx : Q x) (β t : ℝ) : R.truncatedScaledSub x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.origin_mem_cone hQ hf hp) (R.T.tensorPow_mem _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem antitone_ray_approx (hx : Q x) (β : ℝ) : Antitone (R.truncatedScaledSub x β) := fun s _ hst =>
  le_inf inf_le_left (R.inf_shift_scaled_le_shift_scaled hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem upper_ray_inf_and_tendsto (hx : Q x) (β : ℝ) : R.T.isClosedGLB (Set.range (R.truncatedScaledSub x β)) (R.upperRay x β) ∧
    ∀ φ, R.T.toMeasuredSystem.ControlledApprox atTop (R.truncatedScaledSub x β) fun _ => R.T.joinShiftedUnit φ (R.upperRay x β) :=
  Closed2.closedInf_antitone_tendsto (R.ray_approx_mem_closed hQ hf hp hx β) (R.antitone_ray_approx hQ hf hp hx β)
private theorem upper_ray_mem_closed (hx : Q x) (β : ℝ) : R.upperRay x β ∈ R.T.C Unit := (R.upper_ray_inf_and_tendsto hQ hf hp hx β).1.1
private theorem upper_ray_le_approx (hx : Q x) (β t : ℝ) : R.upperRay x β ≤ R.truncatedScaledSub x β t :=
  (R.upper_ray_inf_and_tendsto hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem shift_overlap_upper_ray (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.shiftOverlap (R.upperRay x β) φ = φ * scaledGaussianTail x.norm β := by
  refine tendsto_nhds_unique (Closed2.tendsto_shiftOverlap_of_controlled (R.upper_ray_mem_closed hQ hf hp hx β) (R.upper_ray_le_approx hQ hf hp hx β)
    ((R.upper_ray_inf_and_tendsto hQ hf hp hx β).2 φ)) (((tendsto_gaussianHinge_shift_sub x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, truncatedScaledSub, R.shift_overlap_inf_eq_hinge_sub hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).norm_scale (Real.exp_pos t)]
theorem upper_ray_saturated_and_growth (hx : Q x) (β : ℝ) :
    R.T.isIntegralSaturated (R.upperRay x β) ∧ R.T.growthRate (R.upperRay x β) = scaledGaussianTail x.norm β := by
  have e : R.T.growthRate (R.upperRay x β) = scaledGaussianTail x.norm β := (R.shift_overlap_upper_ray hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(Closed2.saturated_iff_growth_eq_mul (R.upper_ray_mem_closed hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.shift_overlap_upper_ray hQ hf hp hx β hφ], e⟩
  rw [Closed2.pow_unit]
  exact (R.upper_ray_le_approx hQ hf hp hx β 0).trans inf_le_left
theorem antitone_upper_ray (hx : Q x) : Antitone (R.upperRay x) := fun β β' h =>
  (R.upper_ray_inf_and_tendsto hQ hf hp hx β).1.2.2 _ (R.upper_ray_mem_closed hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.upper_ray_le_approx hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed2.shift_antitone
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem upper_ray_scale (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.upperRay (x.rescaleTime ξ) (ξ * β) = R.upperRay x β := by
  have e : R.truncatedScaledSub (x.rescaleTime ξ) (ξ * β) = R.truncatedScaledSub x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, truncatedScaledSub, PartitionPath.scale_scale, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [upperRay, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem upper_ray_top_path (β : ℝ) : R.upperRay PartitionPath.zeroPath β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.upper_ray_saturated_and_growth hQ hf hp hQ.zero β
  rw [PartitionPath.norm_zero2, gaussianTail_zero] at hr
  split_ifs at hr ⊢
  · refine (hP.eq_of_bound Closed2.saturated_origin_pow_growth_rate.1 ?_ ?_).trans (Closed2.pow_unit _)
    · rw [Closed2.pow_unit]; exact (R.upper_ray_le_approx hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, Closed2.saturated_origin_pow_growth_rate.2]; simp
  · exact (Closed2.saturated_bot_growth_rate.1.eq_of_bound hP bot_le (by rw [hr, Closed2.saturated_bot_growth_rate.2])).symm
theorem isClosedLUB_shifted_upper_rays (hx : Q x) : R.T.isClosedLUB (Set.range fun β => R.T.scale2 (-β) (R.upperRay x β)) (R.U x) := by
  have hr := R.upper_ray_saturated_and_growth hQ hf hp hx
  have hi : ∀ b, R.T.growthRate (R.upperRay x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      scaledGaussianTail x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, hWitness⟩ := Closed2.exists_lub_volume_eq_integral (fun b => (hr b).1) (R.antitone_upper_ray hQ hf hp hx)
    ((integrable_centered_gaussianTail x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.upperRay x b ≤ R.T.scale2 b (R.U x) := by
      simpa [truncatedScaledSub, PartitionPath.scale_one] using (R.upper_ray_le_approx hQ hf hp hx b 0).trans inf_le_right
    calc R.T.scale2 (-b) (R.upperRay x b) ≤ R.T.scale2 (-b) (R.T.scale2 b (R.U x)) :=
          (Closed2.shift_le_shift_iff _ (R.upper_ray_mem_closed hQ hf hp hx b) (R.T.tensorPow_mem _ _ hU)).2 h1
      _ = R.U x := by rw [← Closed2.shift_add5 _ _ hU, neg_add_cancel, Closed2.shift_zero hU])
  have h0 := (R.exists_point_of_gaussian_bound hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have hCoeffEqZero : R.T.toMeasuredLattice.volume3 n = 0 := by
    rw [hWitness]; exact (integral_congr_ae (.of_forall hi)).trans (integral_centered_gaussianTail_eq_zero _)
  obtain rfl : n = R.U x := by
    by_contra hNonzero
    exact (R.T.toMeasuredLattice.strictMono_volume Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.U_mem_lattice hx⟩ from
      lt_of_le_of_ne le fun h => hNonzero (congrArg Subtype.val h))).ne (hCoeffEqZero.trans h0.symm)
  exact hs
theorem upper_ray_equivariant (a : R.T.GroupAction2 (finiteRenamingGroup N)) (ha : ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : finiteRenamingGroup N) (hx : Q x) (β : ℝ) : a.app g (R.upperRay x β) = R.upperRay (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [Closed2.pow_unit] using a.o g Unit
  have e : a.app g '' Set.range (R.truncatedScaledSub x β) = Set.range (R.truncatedScaledSub (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, truncatedScaledSub, truncatedScaledSub, a.inf2 g (R.origin_mem_cone hQ hf hp) (R.T.tensorPow_mem _ _ (R.mem _ hs)),
      a.scale2 _ _ _ (R.mem _ hs), ha g _ hs, PartitionPath.scale_transfer, ho]
  have h := a.preserves_family_relation g (by rintro _ ⟨t, rfl⟩; exact R.ray_approx_mem_closed hQ hf hp hx β t) (R.upper_ray_inf_and_tendsto hQ hf
      hp hx β).1
  rw [e] at h
  refine h.unique2 ?_
  rw [upperRay, Closed2.closedInf]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem tendsto_ray_span_shift_overlap {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → PartitionPath N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.shiftOverlap (SubmoduleModel.Sub.columnImageSpan v fun i => R.truncatedScaledSub (y i) (b i) t) φ) atTop
      (𝓝 (R.T.shiftOverlap (SubmoduleModel.Sub.columnImageSpan v fun i => R.upperRay (y i) (b i)) φ)) :=
  Closed2.tendsto_shiftOverlap_of_controlled (Closed2.matrixSpan_mem_closed v fun i => R.upper_ray_mem_closed hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => SubmoduleModel.Sub.vectorImage_mono _ (R.upper_ray_le_approx hQ hf hp (hy i) (b i) t))
    (Closed2.controlledApprox_matrix_span v fun i => (R.upper_ray_inf_and_tendsto hQ hf hp (hy i) (b i)).2 φ)
set_option linter.unusedVariables false in
theorem ray_span_shift_overlap_scale {integerShift : Type} (x x' : integerShift → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zeroPath ∧ x' a = PartitionPath.zeroPath) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → HasStandardBasisColumns v → f ⟨v, fun i => (x' (a i)).rescaleTime (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).rescaleTime (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.shiftOverlap (SubmoduleModel.Sub.columnImageSpan v fun i => R.upperRay (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.shiftOverlap (SubmoduleModel.Sub.columnImageSpan v fun i => R.upperRay (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have ho := R.origin_mem_cone hQ hf hp
  have hs : ∀ {y : PartitionPath N}, Q y → ∀ t, Q (y.rescaleTime (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (integerShift × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.scale2 p.2 (R.U ((x p.1.1).rescaleTime (Real.exp
      p.1.2)))
  let V' : (integerShift × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.scale2 (c * p.2) (R.U ((x' p.1.1).rescaleTime (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : BlockExpr ℤ _ ι) => BlockExpr.volume_eval_scale R.T.toMeasuredLattice
      R.T.toMeasuredLattice V V'
    (fun p => Closed2.shift_mem_lattice _ (R.U_mem_lattice (hs (hx _) _))) (fun p => Closed2.shift_mem_lattice _ (R.U_mem_lattice (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α hWitness =>
    R.volume_span_shift_scale hQ (fun p : integerShift × ℝ => (x p.1).rescaleTime (Real.exp p.2)) (fun p => (x' p.1).rescaleTime
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', PartitionPath.scale_one]⟩ c
      (fun v a β hWitness => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) hWitness) hc v hWitness
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.shiftOverlap (SubmoduleModel.Sub.columnImageSpan v fun i => R.truncatedScaledSub (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.shiftOverlap (SubmoduleModel.Sub.columnImageSpan v fun i => R.truncatedScaledSub (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := BlockExpr.exists_eval_eq_pow (R := ℤ) (((a₀, 0), φ) : (integerShift × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := BlockExpr.exists_matrix_span_sup_expression v
      (fun i => .infComap 1 (.gen (((a₀, 0), 0) : (integerShift × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', BlockExpr.eval, SubmoduleModel.Sub.comap_one, h₀, h₀', Real.exp_zero, PartitionPath.scale_one, R.U_zero,
      mul_zero, Closed2.shift_zero ho, MeasuredSystem.rel_sup_left] at h
    simp only [Closed2.shiftOverlap, truncatedScaledSub, hm, Closed2.shift_pow _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.tendsto_ray_span_shift_overlap hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.tendsto_ray_span_shift_overlap hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end Realization

end AuxiliaryTheory
