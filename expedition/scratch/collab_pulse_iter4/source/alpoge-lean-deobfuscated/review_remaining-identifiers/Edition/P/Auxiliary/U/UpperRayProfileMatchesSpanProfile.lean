/- Reading edition
Compares the growth profile of spans of upper rays with the column span dimension profile,
showing equal interval integrals via cut-off schemes and then equality at zero using
Gaussian tail continuity.
-/

module
public import P.Auxiliary.S.SchemeComparisonHeightGap
public import P.Auxiliary.B.BoundedSpanGrowthEstimates

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.Valuation3

variable (Z : Full2) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)) (hp : SatisfiesHingeLaw PartitionPath.IsFinitelyAdapted (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem upper_ray_saturated_and_growth {x : PartitionPath CoordSlot} (hx : x.IsFinitelyAdapted) (β : ℝ) : R.T.isIntegralSaturated (R.upperRay x β) :=
  (R.upper_ray_saturated_and_growth chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hp hx β).1

theorem upperRay_span_mem_and_le_base (v : Matrix ρ κ ℤ) {x : κ → PartitionPath CoordSlot} (hx : ∀ i, (x i).IsFinitelyAdapted) (b : κ → ℝ) :
    SubmoduleModel.Sub.columnImageSpan v (fun i => R.upperRay (x i) (b i)) ∈ R.T.C ρ ∧
      SubmoduleModel.Sub.columnImageSpan v (fun i => R.upperRay (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => upper_ray_saturated_and_growth Z hℓ R hp (hx i) (b i)
  refine ⟨?_, matrix_span_le_pow v fun i => by simpa only [SubmoduleModel.Sub.pow_unit] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.mapMem _ _ (hr i).1

theorem integral_growth_sub_rank_eq_J [DecidableEq ρ] {s : PathScheme CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) :
    ∫ b, (R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.nestedBound_at_prime hℓ
  have hB := R.integrable_and_bounds_scaled_scheme chainClosure_reachable hΔ.additionLawsExistIff hp s hs
  have hProp : ∀ ξ, 0 < ξ → (s.rescaleTime ξ).IsStandard PartitionPath.IsFinitelyAdapted := fun ξ hξ =>
    ⟨fun i => chainClosure_reachable.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => upperRay_span_mem_and_le_base Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (shiftOverlap_div_monotoneOn (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((Closed2.saturation_and_growth_limit (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      le_of_mul_sub_const_le_mul fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (hProp ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := exists_matrix_value_upper_bound s.v
    refine le_of_mul_sub_const_le_mul (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := log_mul_J_sub_delta_le_of_entropy Z hℓ (hProp ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → PartitionPath CoordSlot} (hx : ∀ i, (x i).IsFinitelyAdapted) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def upperRayGrowthProfile (t : ℝ) : ℝ := R.T.growthRate (R.T.hom_isSaturated (SubmoduleModel.Sub.columnImageSpan v fun i => R.upperRay (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def columnSpanProfile (t : ℝ) : ℝ := FiniteRankModel.size2 (M := Z.M) (SubmoduleModel.Sub.columnImageSpan (intMatrixCast ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem upperRayGrowthProfile_antitone : Antitone (upperRayGrowthProfile Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => upperRay_span_mem_and_le_base Z hℓ R hp v hx fun i => t + b i
  exact growthRate_saturation_mono (m t').1 (m t).1 (m t).2 (shift_span_mono v fun i =>
    R.antitone_upper_ray chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hp (hx i) (by linarith))

omit hℓ hp hx in
theorem columnSpanProfile_antitone : Antitone (columnSpanProfile Z v x b) := fun t t' h =>
  FiniteRankModel.dim_mono (shift_span_mono _ fun i => (Z.F (x i)).anti (by linarith))

theorem growthProfile_drop_le_sum_tail_drop {ε : ℝ} (hε : 0 < ε) : upperRayGrowthProfile Z R v x b (-ε) - upperRayGrowthProfile Z R v x b 0 ≤
    ∑ i, (scaledGaussianTail (x i).norm (b i - ε) - scaledGaussianTail (x i).norm (b i)) := by
  have hr := fun i t => R.upper_ray_saturated_and_growth chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hp (hx i) t
  refine (growth_columnSpan_sub_le_sum_sub v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.antitone_upper_ray chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem dimProfile_drop_le_sum_tail_drop {ε : ℝ} (hε : 0 < ε) : columnSpanProfile Z v x b (-ε) - columnSpanProfile Z v x b 0 ≤
    ∑ i, (scaledGaussianTail (x i).norm (b i - ε) - scaledGaussianTail (x i).norm (b i)) := by
  refine (dim_columnSpan_sub_le_sum_sub2 (M := Z.M) (intMatrixCast ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.val_step_embed chainClosure_reachable Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def cut2 (δ : ℝ) : PathScheme CoordSlot ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => PartitionPath.zeroPath, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem cutoffScheme_isStandard (δ : ℝ) : (cut2 v x b δ).IsStandard PartitionPath.IsFinitelyAdapted :=
  ⟨fun | .inl i => hx i | .inr _ => chainClosure_reachable.zero,
    fun j => ⟨.inr j, fun j' => by simp [cut2, Matrix.one_apply]⟩⟩

theorem growth_cutoffScheme (δ t : ℝ) : R.T.growthRate (R.T.hom_isSaturated (R.towerSpan (cut2 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else upperRayGrowthProfile Z R v x b t := by
  simp only [Realization.towerSpan, cut2]
  rw [columnSpan_fromCols_one (V := R.upperRay PartitionPath.zeroPath (t - δ)) v fun _ => rfl,
    R.upper_ray_top_path chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (upperRay_span_mem_and_le_base Z hℓ R hp v hx _).2, growthRate_saturation_base]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem integrand_cutoffScheme (δ t : ℝ) : normalizedStepDimension (cut2 v x b δ).v (fun i => Z.F ((cut2 v x b δ).x i)) (cut2 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else columnSpanProfile Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [normalizedStepDimension, columnSpan_eq_span_cast, cut2, intMatrixCast, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [columnSpan_fromCols_one (V := (Z.F PartitionPath.zeroPath).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    Filtration2.zero_step]
  by_cases h : t ≤ δ
  · simp [h, FiniteRankModel.dim_top, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem integral_growthProfile_eq_dimProfile {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, upperRayGrowthProfile Z R v x b r = ∫ r in s..t, columnSpanProfile Z v x b r := by
  have hBound := cutoffScheme_isStandard v hx b
  refine interval_integral_eq_of_cutoffs (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (upperRayGrowthProfile_antitone Z hℓ R hp v hx b) (columnSpanProfile_antitone Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← growth_cutoffScheme Z hℓ R hp v hx b, ← integrand_cutoffScheme Z v b]
  · exact (R.integrable_and_bounds_scaled_scheme chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff hp _ (hBound δ)).1
  · exact integrable_centered_column_dim Z.rep.mass (hBound δ).2 _ _
  · rw [integral_growth_sub_rank_eq_J Z hℓ R hp (hBound δ), ← Z.rep.deg _ (hBound δ), integratedColumnDimension]
    simp only [Finite.of_fintype, ↓reduceDIte, normalizedStepDimension]
    convert rfl
end Cut

theorem growthProfile_zero_eq_dimProfile_zero : upperRayGrowthProfile Z R v x b 0 = columnSpanProfile Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (scaledGaussianTail (x i).norm (b i - ε) - scaledGaussianTail (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_gaussianTail_sub (x i).norm (b i)).sub_const (scaledGaussianTail (x i).norm (b i))
  have hf := upperRayGrowthProfile_antitone Z hℓ R hp v hx b
  have hg := columnSpanProfile_antitone Z v (x := x) b
  exact le_antisymm (le_at_zero_of_interval_integral_eq hf hg (integral_growthProfile_eq_dimProfile Z hℓ R hp v hx b) hu
      fun _ => dimProfile_drop_le_sum_tail_drop Z v hx b)
    (le_at_zero_of_interval_integral_eq hg hf (fun h => (integral_growthProfile_eq_dimProfile Z hℓ R hp v hx b h).symm) hu
      fun _ => growthProfile_drop_le_sum_tail_drop Z hℓ R hp v hx b)

end AuxiliaryTheory.Valuation3
