/- Reading edition
Proves total variation estimates under pushforwards, shifts and splittings into quotient
and residue, characterizes box laws and approximate independence, and combines them to
show two independent box-law processes form a joint box law.
-/

module

public import P.Auxiliary.T.TotalVariationUniformIntegerMeasures

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.ModularEquidistribution
open GrowthScale

theorem isBigO_of_le2 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have hBigO : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact hBigO.trans ha

variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem const_div_J_small (C : ℝ) : R.IsInverseScaleError fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, IsInverseScaleError] using this

theorem eventually_J_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop tendsto_scale_atTop 0

theorem small_of_J_mul_le_exp {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.IsInverseScaleError fun i => 2 * u i / Real.exp (z i) := by
  apply isBigO_of_le2 (const_div_J_small 2) (fun i => by positivity)
  filter_upwards [hu, eventually_J_pos] with i hi hIndexJ
  rw [div_le_div_iff₀ (Real.exp_pos _) hIndexJ]
  nlinarith

theorem map_map_loc {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : SampleDomain → α}
    (l : Loc Z) (f : α → β) : (pairConsistencyIndicator.map Z).map f = pairConsistencyIndicator.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (measurable_of_local l)]
  rfl

theorem tv_map_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : SampleDomain → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    totalVariationDistance (pairConsistencyIndicator.map fun ω => f (Z ω)) (p.map f) ≤ totalVariationDistance (pairConsistencyIndicator.map Z) p := by
  have := total_variation_map_le (pairConsistencyIndicator.map Z) p f
  rwa [map_map_loc l] at this

theorem tv_unit_pi {Z : SampleDomain → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    totalVariationDistance (pairConsistencyIndicator.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = totalVariationDistance (pairConsistencyIndicator.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := tv_map_le l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := tv_map_le (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem level_iff {Z : IntegerProcess} {z} : R.BoxLaw Z z ↔
    (∀ i, Loc (Z i)) ∧ R.AdmissibleLogWidth z ∧ R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [tv_unit_pi (l () _)] using h
  · simpa only [tv_unit_pi (l _)] using h

def JointlyUniformIndependent (R : GrowthScale) (Z : IntegerProcess) (z : ℕ → ℝ) (V : τ → IntegerProcess) : Prop :=
  R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, fun β => V β i ω)) ((uniformExpIntervalMeasure (z i)).prod (pairConsistencyIndicator.map fun ω β => V β i ω))

theorem nearUniformIndep_of_level {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (hi : R.ApproxIndependent Z V) : JointlyUniformIndependent R Z z V := by
  have hs := (level_iff.1 h).2.2
  apply isBigO_of_le2 (hi.add hs) (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
  set marginalLaw := pairConsistencyIndicator.map fun ω β => V β i ω
  have step := total_variation_triangle (pairConsistencyIndicator.map fun ω => (Z i ω, fun β => V β i ω)) ((pairConsistencyIndicator.map (Z i)).prod marginalLaw)
    ((uniformExpIntervalMeasure (z i)).prod marginalLaw)
  have hProdTVLe : totalVariationDistance ((pairConsistencyIndicator.map (Z i)).prod marginalLaw) ((uniformExpIntervalMeasure (z i)).prod marginalLaw) ≤ totalVariationDistance (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) := by
    simpa using total_variation_prod_le (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) marginalLaw marginalLaw
  exact step.trans (add_le_add le_rfl hProdTVLe)

theorem JointlyUniformIndependent.level_and_indep_of_nearUniform {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : JointlyUniformIndependent R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.AdmissibleLogWidth z) : R.BoxLaw Z z ∧ R.ApproxIndependent Z V := by
  have hTVCondition : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) := by
    apply isBigO_of_le2 h (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
    have hf := tv_map_le ((l i).pair2 (PrimeCoordinates.Loc.stack fun β => l' β i)) Prod.fst
      ((uniformExpIntervalMeasure (z i)).prod (pairConsistencyIndicator.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨level_iff.2 ⟨l, hz, hTVCondition⟩, ?_⟩
  apply isBigO_of_le2 (h.add hTVCondition) (fun _ => total_variation_nonneg _ _) (Eventually.of_forall fun i => ?_)
  set marginalLaw := pairConsistencyIndicator.map fun ω β => V β i ω
  have step := total_variation_triangle (pairConsistencyIndicator.map fun ω => (Z i ω, fun β => V β i ω)) ((uniformExpIntervalMeasure (z i)).prod marginalLaw)
    ((pairConsistencyIndicator.map (Z i)).prod marginalLaw)
  have hProdTVLe : totalVariationDistance ((uniformExpIntervalMeasure (z i)).prod marginalLaw) ((pairConsistencyIndicator.map (Z i)).prod marginalLaw) ≤ totalVariationDistance (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) := by
    rw [total_variation_symm (pairConsistencyIndicator.map (Z i))]
    simpa using total_variation_prod_le (uniformExpIntervalMeasure (z i)) (pairConsistencyIndicator.map (Z i)) marginalLaw marginalLaw
  exact step.trans (add_le_add le_rfl hProdTVLe)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem tv_add_shift_le {Z : SampleDomain → ℤ} {V : SampleDomain → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z ω + f (V ω), V ω)) ((uniformExpIntervalMeasure z).prod (pairConsistencyIndicator.map V)) ≤
      totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z ω, V ω)) ((uniformExpIntervalMeasure z).prod (pairConsistencyIndicator.map V)) +
        (2 * |N| / Real.exp z + pairConsistencyIndicator.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have hTVMapLe := tv_map_le (l.pair2 l') g ((uniformExpIntervalMeasure z).prod (pairConsistencyIndicator.map V))
  have hMappedProdTVLe : totalVariationDistance (((uniformExpIntervalMeasure z).prod (pairConsistencyIndicator.map V)).map g) ((uniformExpIntervalMeasure z).prod (pairConsistencyIndicator.map V)) ≤
      2 * |N| / Real.exp z + pairConsistencyIndicator.real {ω | N < |(f (V ω) : ℝ)|} := by
    have hShiftTVBound : ∀ v ∉ {v | N < |(f v : ℝ)|}, totalVariationDistance ((uniformExpIntervalMeasure z).map fun x => x + f v) (uniformExpIntervalMeasure z) ≤ 2 * |N| / Real.exp z := by
      intro v hNotLarge
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 hNotLarge) (le_abs_self N)
      calc _ ≤ _ := tvDist_box_translate_le z (f v)
        _ ≤ _ := by gcongr
    refine (tvDist_skew_prod_le (uniformExpIntervalMeasure z) (uniformExpIntervalMeasure z) (pairConsistencyIndicator.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) hShiftTVBound).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurable_of_local l') MeasurableSet.of_discrete]
    rfl
  exact (total_variation_triangle _ _ _).trans (add_le_add hTVMapLe hMappedProdTVLe)

theorem tv_map_fst_le {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : SampleDomain → α} {V : SampleDomain → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    totalVariationDistance (pairConsistencyIndicator.map fun ω => (f (Z ω), V ω)) (p'.prod (pairConsistencyIndicator.map V)) ≤
      totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z ω, V ω)) (p.prod (pairConsistencyIndicator.map V)) + totalVariationDistance (p.map f) p' := by
  have hTVMapLe := tv_map_le (l.pair2 l') (Prod.map f id) (p.prod (pairConsistencyIndicator.map V))
  have hMappedProdTVLe : totalVariationDistance ((p.prod (pairConsistencyIndicator.map V)).map (Prod.map f id)) (p'.prod (pairConsistencyIndicator.map V)) ≤ totalVariationDistance (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using total_variation_prod_le (p.map f) p' (pairConsistencyIndicator.map V) (pairConsistencyIndicator.map V)
  exact (total_variation_triangle _ _ _).trans (add_le_add hTVMapLe hMappedProdTVLe)

theorem tv_div_mod_le {W X : SampleDomain → ℤ} {V : SampleDomain → β} (hLocW : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) pairConsistencyIndicator) :
    totalVariationDistance (pairConsistencyIndicator.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((quotRemModel x Q).prod (pairConsistencyIndicator.map V)) ≤
      (totalVariationDistance (pairConsistencyIndicator.map W) (uniformExpIntervalMeasure x) + 2 * Q / Real.exp x) +
        (totalVariationDistance (pairConsistencyIndicator.map fun ω => (X ω, V ω)) ((uniformExpIntervalMeasure x).prod (pairConsistencyIndicator.map V)) + 2 * Q / Real.exp x) := by
  have := isProbabilityMeasure_uniformMod (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := hLocW.comp (· / (Q : ℤ))
  have hLocModPair : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).pair2 l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) pairConsistencyIndicator :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have hProdAssocAux := tv_map_le (lq.pair2 hLocModPair) MeasurableEquiv.prodAssoc.symm
    ((uniformExpIntervalMeasure (x - Real.log Q)).prod ((uniformMod Q).prod (pairConsistencyIndicator.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at hProdAssocAux
  apply hProdAssocAux.trans
  rw [show pairConsistencyIndicator.map (PrimeCoordinates.pair2 _ _) = _ from hind.map_prod_eq_prod_map_map (measurable_of_local lq).aemeasurable
    (measurable_of_local hLocModPair).aemeasurable]
  apply (total_variation_prod_le _ _ _ _).trans
  apply add_le_add
  · exact (total_variation_triangle _ _ _).trans (add_le_add (tv_map_le hLocW (· / (Q : ℤ)) _) (tvDist_box_div_le x hQ))
  · exact (tv_map_fst_le l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (tvDist_box_mod_le x hQ))
end Index

theorem pair_level_of_indep {X Y : IntegerProcess} {x y} (hX : R.BoxLaw X x) (hY : R.BoxLaw Y y) (h : R.ApproxIndependent X fun _ : Unit => Y) :
    R.JointBoxLaw ![X, Y] ![x, y] := by
  have hc := (JointBoxLaw.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end AuxiliaryTheory.GrowthScaleModels.ModularEquidistribution
