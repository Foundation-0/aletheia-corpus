/- Reading edition
Defines partial shears on integer process families and their additive surjective form,
builds level weights from sign data, and proves limits for log-squared and constant-log
scales along the growth filter.
-/

module

public import P.Auxiliary.L.LevelPointShearDistances
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraintsPart2
public import P.Auxiliary.S.ShearMatricesAndValuationCancellation
import P.Auxiliary.D.DifferenceQuotientAndLogShiftLemmas
import P.Auxiliary.G.GrowthScaleBoxLawEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2
open GrowthScaleModels GrowthScaleModels.GrowthScale

section Frames
variable {n : ℕ}

theorem zero_shear_eq_self (Z : IsPlaneNorm n → IntegerProcess) : survives (0 : CoordinateFamily IntegerSequence) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [survives]

def partialShear (s : Finset (SignedDigitExpansion n)) (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) : IsPlaneNorm n → IntegerProcess
  | (β, false) => if β ∈ s then Z (β, false) + y β.slot • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_shear_empty (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) : partialShear ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear]

theorem partial_shear_univ (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) : partialShear Finset.univ y Z = survives y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear, survives]

theorem partial_shear_insert {s : Finset (SignedDigitExpansion n)} {β : SignedDigitExpansion n} (hβ : β ∉ s) (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) :
    partialShear (insert β s) y Z = TransvectionCancel.shearMatrix (β, false) (β, true) (y β.slot) (partialShear s y Z) := by
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [partialShear, TransvectionCancel.shearMatrix, hβ]
    · simp [partialShear, TransvectionCancel.shearMatrix, h]
  · simp [partialShear, TransvectionCancel.shearMatrix]

theorem shear_induction {P : (IsPlaneNorm n → IntegerProcess) → Prop} {y : CoordinateFamily IntegerSequence} {Z : IsPlaneNorm n → IntegerProcess} (base : P Z)
    (step : ∀ V β, P V → P (TransvectionCancel.shearMatrix (β, false) (β, true) (y β.slot) V)) : P (survives y Z) := by
  have key : ∀ s : Finset (SignedDigitExpansion n), P (partialShear s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [partial_shear_empty] using base) ?_
    intro β s hβ ih
    rw [partial_shear_insert hβ]
    exact step _ _ ih
  simpa [partial_shear_univ] using key Finset.univ

def shearAddHom {A : Type} [CommRing A] (y : CoordinateFamily A) : (IsPlaneNorm n → A) →+ (IsPlaneNorm n → A) where
  toFun := survives y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [survives]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [survives, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem shear_add_hom_surjective {A : Type} [CommRing A] (y : CoordinateFamily A) :
    Function.Surjective (shearAddHom (n := n) y) := by
  intro v
  refine ⟨survives (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show survives y (survives (-y) v) (β, false) = v (β, false)
    simp only [survives, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem slot_eq_six_iff_none {β : SignedDigitExpansion n} : β.slot = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [SignedDigitExpansion.slot]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [SignedDigitExpansion.slot, this]

theorem level_lt_of_pos (hn : 0 < n) (β : SignedDigitExpansion n) : β.depth3 < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [SignedDigitExpansion.depth3] using hn
  · simp [SignedDigitExpansion.depth3]

def ord2 (hn : 0 < n) (β : SignedDigitExpansion n) : Fin n := ⟨β.depth3, level_lt_of_pos hn β⟩

def representativeOrZero (s t : SignedDigitExpansion n → ℝ≥0) (α : IsPlaneNorm n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_eq_block_level_weights (hn : 0 < n) (s t : SignedDigitExpansion n → ℝ≥0) :
    wt s t = blockLevelWeights (fun α => ord2 hn α.1) (representativeOrZero s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, blockLevelWeights, levelWeight, ord2, representativeOrZero, Fin.ext_iff]

theorem wt_apply_false (hn : 0 < n) (s t : SignedDigitExpansion n → ℝ≥0) (β : SignedDigitExpansion n) (j : Fin n) :
    wt s t ((β, false), j) = levelWeight (ord2 hn β) (s β) j := by
  simp [wt, levelWeight, ord2, Fin.ext_iff]

theorem wt_apply_true (hn : 0 < n) (s t : SignedDigitExpansion n → ℝ≥0) (β : SignedDigitExpansion n) (j : Fin n) :
    wt s t ((β, true), j) = levelWeight (ord2 hn β) (t β) j := by
  simp [wt, levelWeight, ord2, Fin.ext_iff]

theorem wt_add (s s' t t' : SignedDigitExpansion n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul (ξ : ℝ≥0) (s t : SignedDigitExpansion n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff (hn : 0 < n) {s t : SignedDigitExpansion n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [wt_apply_false hn, levelWeight] using congrFun h ((β, false), ord2 hn β)
    · simpa [wt_apply_true hn, levelWeight] using congrFun h ((β, true), ord2 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem wt_of_slot_six_indicator (hn : 0 < n) {s : SignedDigitExpansion n → ℝ≥0} (hs : ∀ β, s β = if SignedDigitExpansion.slot β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then levelWeight (ord2 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [wt_apply_false hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [SignedDigitExpansion.slot]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [SignedDigitExpansion.slot, this, levelWeight]
  · simp [wt]

end Weights

theorem eq_zero_of_K_eq_zero {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {Z : σ → IntegerProcess}
    (h : HeightModel.StructuralData R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  have hs := c.dist_comb_sq a 0
  rw [hc, e, ← hc, c.comb_zero, dist_self, block_min_gram_sum_eq_sum_blocks2] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.growth; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.growth; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : GrowthScale}

theorem tendsto_log_squared_div_scale : Tendsto (fun i => R.logSquaredScale i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, GrowthScale.logSquaredScale]

theorem tendsto_mul_scale_div_scale2 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem log_squared_admissible_budget_zero : R.AdmissibleLogWidth R.logSquaredScale ∧ R.budget R.logSquaredScale = 0 := by
  exact GrowthScaleModels.GrowthScale.admissible_of_tendsto_div_scale (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    tendsto_log_squared_div_scale

theorem mul_scale_admissible_budget {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.AdmissibleLogWidth (fun i => t * R.J i) ∧ R.budget (fun i => t * R.J i) = t := by
  refine GrowthScaleModels.GrowthScale.admissible_of_tendsto_div_scale ?_ h2 (tendsto_mul_scale_div_scale2 t)
  filter_upwards [(tendsto_log_squared_div_scale (R := R)).eventually (gt_mem_nhds h0),
    (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R)).eventually_gt_atTop 0] with i h1 hIndexJ
  rw [div_lt_iff₀ hIndexJ] at h1
  exact h1.le

theorem tendsto_log_size_div_scale {u : IntegerSequence} (h : R.ExpBounded u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine GrowthScaleModels.GrowthScale.tendsto_ultralimit_of_bounded (C := |C|) ?_
  filter_upwards [hC, (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R)).eventually_gt_atTop 0] with i hi hIndexJ
  have hLogMaxNonneg : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) hIndexJ.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg hLogMaxNonneg, abs_of_pos hIndexJ, div_le_iff₀ hIndexJ]
  exact hl

theorem tendsto_const_log_size_div_scale (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R))

theorem eventually_scaled_size_le_exp {u : IntegerSequence} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logSquaredScale i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.logSquaredScale i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (tendsto_log_squared_div_scale (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R)).eventually_gt_atTop 0] with i h1 h3 hIndexJ
  rw [div_lt_iff₀ hIndexJ] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.logSquaredScale i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.logSquaredScale i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.logSquaredScale i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hIndexJ, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem small_const_smul_of_log_squared_box {X : IntegerProcess} (h : R.BoxLaw X R.logSquaredScale) (c : ℤ) : R.Small2 ((c : IntegerSequence) • X) := by
  intro ε hε
  refine TransvectionCancel.imported_below_smul h.le_ack_five_factorial_add _ ?_
  filter_upwards [eventually_scaled_size_le_exp (u := fun _ => c) (tendsto_const_log_size_div_scale c) hε,
    (GrowthScaleModels.GrowthScale.tendsto_scale_atTop (R := R)).eventually_ge_atTop 1] with i hi hIndexJ
  have e : |((c : IntegerSequence) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.logSquaredScale i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.logSquaredScale i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hIndexJ
    _ ≤ _ := hi

theorem pair_smul_independence_error {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    {α γ : σ} (hNonzero : γ ≠ α)
    (u : IntegerSequence) : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((pairConsistencyIndicator.map (Z α i)).prod (pairConsistencyIndicator.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.const_mul2 3).mono (fun i => total_variation_nonneg _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := measurable_local_family fun α => hl α i
  set P := pairConsistencyIndicator.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => uniformExpIntervalMeasure (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let scaledCoord : (σ → ℤ) → ℤ := fun v => u i * v γ
  have hfMeasurable : Measurable f := Measurable.of_discrete
  have hFaMeas : Measurable fa := Measurable.of_discrete
  have hMapMeas : Measurable scaledCoord := Measurable.of_discrete
  have e1 : pairConsistencyIndicator.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map hfMeasurable hg]; rfl
  have e2 : pairConsistencyIndicator.map (Z α i) = P.map fa := by rw [Measure.map_map hFaMeas hg]; rfl
  have hScaledMapEq : pairConsistencyIndicator.map ((u • Z γ) i) = P.map scaledCoord := by rw [Measure.map_map hMapMeas hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have hJointMapProd : Q.map f = (Q.map fa).prod (Q.map scaledCoord) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : scaledCoord = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      GrowthScaleModels.Encoding2.map_pi_pair_of_ne _ hNonzero.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, hScaledMapEq]
  have t1 : totalVariationDistance (P.map f) (Q.map f) ≤ totalVariationDistance P Q := total_variation_map_le P Q f
  have t2 : totalVariationDistance (Q.map fa) (P.map fa) ≤ totalVariationDistance Q P := total_variation_map_le Q P fa
  have hCoordVariationLe : totalVariationDistance (Q.map scaledCoord) (P.map scaledCoord) ≤ totalVariationDistance Q P := total_variation_map_le Q P scaledCoord
  have hProdVariationBound := total_variation_prod_le (Q.map fa) (P.map fa) (Q.map scaledCoord) (P.map scaledCoord)
  have hVariationTriangle := total_variation_triangle (P.map f) (Q.map f) ((P.map fa).prod (P.map scaledCoord))
  rw [hJointMapProd] at t1 hVariationTriangle
  rw [total_variation_symm Q P] at t2 hCoordVariationLe
  linarith

end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2
