/- Reading edition
Proves monotonicity and containment properties of spans of bounded elements, finiteness of
relative values below powers of the base, monotone growth rates, and subadditive
differences of growth rates.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Auxiliary.N.NormalizedStepDimensionIntegral
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Valuation3
open SubmoduleModel SubmoduleModel.Sub
universe u

section PP
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem mapVector_le_columnSpan (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) : (U i).mapVector (fun j => v j i) ≤ columnImageSpan v U :=
  Finset.le_sup (f := fun i => (U i).mapVector fun j => v j i) (Finset.mem_univ i)

theorem shift_span_mono (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : columnImageSpan v U ≤ columnImageSpan v V :=
  Finset.sup_mono_fun fun i _ => SubmoduleModel.Sub.vectorImage_mono _ (h i)

theorem mapVector_le_pow (v : ρ → R) (U : M.Sub Unit) : U.mapVector v ≤ U.pow ρ := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
  exact SubmoduleModel.Sub.mem_step_iff_fixed.2 fun i => U.1.smul_mem (v i) hw

theorem matrix_span_le_pow (v : Matrix ρ κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    columnImageSpan v U ≤ V.pow ρ :=
  Finset.sup_le fun i _ => (mapVector_le_pow _ _).trans (SubmoduleModel.Sub.pow_mono (h i))

theorem columnSpan_fromCols_one [DecidableEq ρ] (v : Matrix ρ κ R) {U : κ ⊕ ρ → M.Sub Unit} {V : M.Sub Unit}
    (h : ∀ j, U (.inr j) = V) : columnImageSpan (Matrix.fromCols v 1) U = columnImageSpan v (fun i => U (.inl i)) ⊔ V.pow ρ := by
  have hp : V.pow ρ ≤ columnImageSpan (1 : Matrix ρ ρ R) fun _ => V := by
    refine SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_
    rw [show x = ∑ j, fun k => (1 : Matrix ρ ρ R) k j • x j by funext k; simp [Matrix.one_apply]]
    exact Submodule.sum_mem _ fun j _ => SubmoduleModel.Sub.le_iff_pointwise.1 (mapVector_le_columnSpan (1 : Matrix ρ ρ R) (fun _ => V) j)
      (SubmoduleModel.Sub.mem_vectorImage.2 ⟨x j, SubmoduleModel.Sub.mem_step_iff_fixed.1 hx j, rfl⟩)
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rcases i with i | j
    · exact le_trans (by simpa using mapVector_le_columnSpan v (fun i => U (.inl i)) i) le_sup_left
    · exact le_trans (by rw [h j]; exact mapVector_le_pow _ _) le_sup_right
  · refine sup_le (Finset.sup_le fun i _ => ?_) (hp.trans (Finset.sup_le fun j _ => ?_))
    · simpa using mapVector_le_columnSpan (Matrix.fromCols v 1) U (.inl i)
    · simpa [h j] using mapVector_le_columnSpan (Matrix.fromCols v 1) U (.inr j)
end PP

theorem rel_columnSpan_le_sum {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.toSubmoduleModel.Sub Unit) {V : κ → M.toSubmoduleModel.Sub Unit} {B : M.toSubmoduleModel.Sub ρ}
    (h : ∀ i, (V i).mapVector (fun j => v j i) ≤ B) : M.rel (columnImageSpan v U) B ≤ ∑ i, M.rel (U i) (V i) := by
  classical
  suffices ∀ s : Finset κ, M.rel (s.sup fun i => (U i).mapVector fun j => v j i) B ≤ ∑ i ∈ s, M.rel (U i) (V i) from
    this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sup_empty, M.rel_eq_zero_of_le bot_le, Finset.sum_empty]
  · intro a s ha ih
    rw [Finset.sup_insert, Finset.sum_insert ha]
    refine le_self_add.trans ((M.rel_submodular _ _ _).trans (add_le_add ?_ ih))
    exact (M.rel_anti_right _ (h a)).trans (M.rel_map_le _ _ _)

theorem dim_columnSpan_sub_le_sum_sub2 {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, V i ≤ U i) :
    FiniteRankModel.size2 (M := M) (columnImageSpan v U) - FiniteRankModel.size2 (M := M) (columnImageSpan v V) ≤ ∑ i, (FiniteRankModel.size2 (U i) - FiniteRankModel.size2 (V i)) := by
  have key := rel_columnSpan_le_sum M.toMeasuredSystem v U (V := V) (B := columnImageSpan v V) fun i => mapVector_le_columnSpan v V i
  rw [← FiniteRankModel.rel_toReal_eq_dim_sub (shift_span_mono v h), ← Finset.sum_congr rfl fun i _ => FiniteRankModel.rel_toReal_eq_dim_sub (h i),
    ← ENNReal.toReal_sum fun i _ => FiniteRankModel.rel_ne_top _ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => FiniteRankModel.rel_ne_top _ _) key

section Closed
variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem rel_shifted_base_ne_top (ho : S ≤ T.o.pow ρ) (φ : ℝ) : T.rel S (T.scale2 φ (T.o.pow ρ)) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.shift_mem_lattice φ (T.base_mem_closed ρ))).2 (T.toMeasuredSystem.rel_mono_left ho _)

theorem shiftOverlap_mono (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') (φ : ℝ) : T.shiftOverlap S φ ≤ T.shiftOverlap S' φ :=
  ENNReal.toReal_mono (rel_shifted_base_ne_top ho φ) (T.toMeasuredSystem.rel_mono_left le _)

theorem growthRate_saturation_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') :
    T.growthRate (T.hom_isSaturated S) ≤ T.growthRate (T.hom_isSaturated S') := by
  obtain ⟨hp, hle, -⟩ := Closed2.saturation_and_growth_limit hS' ho
  exact shiftOverlap_mono hp.2.1 (Closed2.saturation_le_of_le_saturated hS hp (le.trans hle)) 1

theorem growthRate_saturation_base : T.growthRate (T.hom_isSaturated (T.o.pow ρ)) = Fintype.card ρ := by
  rw [le_antisymm (Closed2.saturation_le_of_le_saturated Closed2.base_pow_mem_closed Closed2.saturated_origin_pow_growth_rate.1 le_rfl) (Closed2.saturation_and_growth_limit Closed2.base_pow_mem_closed le_rfl).2.1]
  exact Closed2.saturated_origin_pow_growth_rate.2

theorem shiftOverlap_div_monotoneOn (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) :
    MonotoneOn (fun φ => T.shiftOverlap S φ / φ) (Set.Ioi 0) := by
  have h0 : T.shiftOverlap S 0 = 0 := by
    rw [Closed2.shiftOverlap, Closed2.shift_zero Closed2.base_pow_mem_closed, T.rel_eq_zero_of_le ho, ENNReal.toReal_zero]
  intro x hx y hy hxy
  have := (Closed2.convexOn_growth hS ho).secant_mono (a := 0) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_of_lt hx))
    (Set.mem_Ici.2 (le_of_lt hy)) (ne_of_gt hx) (ne_of_gt hy) hxy
  simpa [h0] using this

theorem growth_columnSpan_sub_le_sum_sub (v : Matrix ρ κ ℤ) {U V : κ → T.Sub Unit} (hU : ∀ i, T.isIntegralSaturated (U i)) (hV : ∀ i, T.isIntegralSaturated (V i))
    (h : ∀ i, V i ≤ U i) :
    T.growthRate (T.hom_isSaturated (columnImageSpan v U)) - T.growthRate (T.hom_isSaturated (columnImageSpan v V)) ≤ ∑ i, (T.growthRate (U i) - T.growthRate (V i)) := by
  have hPowUnit : T.o.pow Unit = T.o := Closed2.pow_unit _
  have hBaseMemClosed : T.o ∈ T.C Unit := by simpa [hPowUnit] using Closed2.base_pow_mem_closed (T := T) (ι := Unit)
  have mem : ∀ W : κ → T.Sub Unit, (∀ i, T.isIntegralSaturated (W i)) → columnImageSpan v W ∈ T.C ρ ∧ columnImageSpan v W ≤ T.o.pow ρ :=
    fun W hW => ⟨Closed2.matrixSpan_mem_closed v fun i => (hW i).1, matrix_span_le_pow v fun i => (hW i).2.1.trans hPowUnit.le⟩
  have d (i) : 0 ≤ T.growthRate (U i) - T.growthRate (V i) := sub_nonneg.2 (shiftOverlap_mono (hU i).2.1 (h i) 1)
  have step (φ : ℝ) (hφ : 0 ≤ φ) :
      T.shiftOverlap (columnImageSpan v U) φ ≤ φ * ∑ i, (T.growthRate (U i) - T.growthRate (V i)) + T.shiftOverlap (columnImageSpan v V) φ := by
    have hcol (i) : (T.joinShiftedUnit φ (V i)).mapVector (fun j => v j i) ≤ T.scale2 φ (T.o.pow ρ) ⊔ columnImageSpan v V := by
      rw [Closed2.joinShiftedUnit, SubmoduleModel.Sub.mapVector, SubmoduleModel.Sub.map_sup2, sup_comm]
      exact sup_le_sup ((mapVector_le_pow _ _).trans_eq (by rw [hPowUnit, Closed2.shift_pow φ hBaseMemClosed])) (mapVector_le_columnSpan v V i)
    have hi (i) : T.rel (U i) (T.joinShiftedUnit φ (V i)) ≤ ENNReal.ofReal (φ * (T.growthRate (U i) - T.growthRate (V i))) := by
      have := (hU i).rel_le_mul_growth_rate_sub_inf (hV i) hφ; rwa [inf_eq_right.2 (h i)] at this
    have hSumBound := (T.toMeasuredSystem.rel_triangle _ _ _).trans (add_le_add ((rel_columnSpan_le_sum T.toMeasuredSystem v U hcol).trans
      ((Finset.sum_le_sum fun i _ => hi i).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hφ (d i)).symm))
      (T.toMeasuredSystem.rel_sup_eq_right_of_le le_rfl (columnImageSpan v V)).le)
    have fin := rel_shifted_base_ne_top (mem V hV).2 φ
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, fin⟩) hSumBound).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top fin, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ =>
      mul_nonneg hφ (d i)), Finset.mul_sum]; rfl
  have := le_of_tendsto_of_tendsto (Closed2.saturation_and_growth_limit (mem U hU).1 (mem U hU).2).2.2
    ((Closed2.saturation_and_growth_limit (mem V hV).1 (mem V hV).2).2.2.const_add (∑ i, (T.growthRate (U i) - T.growthRate (V i)))) <| by
      filter_upwards [eventually_gt_atTop 0] with φ hφ
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith [step φ hφ.le]
  linarith
end Closed

end AuxiliaryTheory.Valuation3
