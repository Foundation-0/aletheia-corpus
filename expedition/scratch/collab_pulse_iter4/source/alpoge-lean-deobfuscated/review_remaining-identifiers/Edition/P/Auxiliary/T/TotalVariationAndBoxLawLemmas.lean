/- Reading edition
Proves measurability, symmetry, triangle, pushforward and product bounds for total
variation, plus ultralimit budget facts and closure of approximate box laws under
composition, coupling and independent extension.
-/

module

public import P.Auxiliary.U.UltrafilterProcessLawFramework
import P.Auxiliary.P.ProductMeasuresAndUniformIntegerBoxesPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace AuxiliaryTheory.GrowthScaleModels

theorem measurable_of_local {α : Type} [MeasurableSpace α] {f : SampleDomain → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  simpa only [Function.comp_def, AuxiliaryTheory.PrimeCoordinates.Locality.apply_extend_restrict hI] using
    (measurable_of_countable fun x => f (extend2 I x)).comp
        (AuxiliaryTheory.PrimeCoordinates.Locality.measurable_restrict I)
private theorem local_coord (n : CoordSlot) : Loc fun ω : SampleDomain => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem measurable_renaming (g : finiteRenamingGroup) : Measurable (g.1 : SampleDomain → SampleDomain) :=
  measurable_pi_iff.2 fun m => measurable_of_local ((local_coord m).rename2 g⁻¹)
theorem map_renaming_eq_self (g : finiteRenamingGroup) : pairConsistencyIndicator.map g.1 = pairConsistencyIndicator := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (measurable_renaming g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := AuxiliaryTheory.PrimeCoordinates.prob_rename g⁻¹ (A := fun ω : SampleDomain => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (measurable_renaming g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (uniformExpIntervalMeasure z) := PiMeasureBox.box_measure_is_probability z

section DiscreteMeasure2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem total_variation_nonneg (p q : Measure α) : 0 ≤ totalVariationDistance p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem total_variation_symm (p q : Measure α) : totalVariationDistance p q = totalVariationDistance q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem total_variation_self (p : Measure α) : totalVariationDistance p p = 0 := by
  simp [totalVariationDistance]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem abs_sub_le_total_variation (A : Set α) : |p.real A - q.real A| ≤ totalVariationDistance p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem total_variation_triangle : totalVariationDistance p r ≤ totalVariationDistance p q + totalVariationDistance q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_total_variation p q A)
      (abs_sub_le_total_variation q r A))
theorem total_variation_map_le (f : α → β) : totalVariationDistance (p.map f) (q.map f) ≤ totalVariationDistance p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact abs_sub_le_total_variation p q _
private theorem measure_le_add_total_variation (A : Set α) : p A ≤ q A + ENNReal.ofReal (totalVariationDistance p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (total_variation_nonneg p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (abs_sub_le_total_variation p q A)])
private theorem prod_real_le_add_total_variations (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (totalVariationDistance p q + totalVariationDistance p' q') := by
  have n := total_variation_nonneg p q
  have n' := total_variation_nonneg p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (totalVariationDistance p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => measure_le_add_total_variation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (totalVariationDistance p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => measure_le_add_total_variation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (totalVariationDistance p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem total_variation_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    totalVariationDistance (p.prod p') (q.prod q') ≤ totalVariationDistance p q + totalVariationDistance p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := prod_real_le_add_total_variations p q p' q' hA
  have h2 := prod_real_le_add_total_variations q p q' p' hA
  rw [total_variation_symm q, total_variation_symm q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem total_variation_pi_le_sum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : totalVariationDistance (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, totalVariationDistance (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    totalVariationDistance (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, totalVariationDistance (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => totalVariationDistance (μ a) (ν a)]
    exact (total_variation_map_le _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← PiMeasureBox.map_option_elim_pi, ← PiMeasureBox.map_option_elim_pi]
    rw [Fintype.sum_option]
    exact (total_variation_map_le _ _ _).trans ((total_variation_prod_le _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem total_variation_le_disagreement {f g : SampleDomain → α} (hf : Loc f) (hg : Loc g) :
    totalVariationDistance (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map g) ≤ pairConsistencyIndicator.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (measurable_of_local hf) .of_discrete,
      map_measureReal_apply (measurable_of_local hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end DiscreteMeasure2

theorem measurable_local_family {σ : Type} {Z : σ → SampleDomain → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => measurable_of_local (h α)
theorem disagreement_family_le_sum {σ : Type} [Fintype σ] (Z Z' : σ → SampleDomain → ℤ) :
    pairConsistencyIndicator.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, pairConsistencyIndicator.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem indepFun_of_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : SampleDomain → α} {g : SampleDomain → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g pairConsistencyIndicator := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := AuxiliaryTheory.PrimeCoordinates.Locality.prob_and_eq_mul_of_indep h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem map_box_values_eq_pi {τ : Type} [Fintype τ] {w : τ → ℝ} {E : SampleDomain → ∀ β, PiMeasureBox.box
    (w β)} (hE : Uniform2 E) :
    pairConsistencyIndicator.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => uniformExpIntervalMeasure (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => measurable_of_local (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ PiMeasureBox.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [AuxiliaryTheory.PrimeCoordinates.prob] at e
    rw [e]
    simp [PiMeasureBox.box_measure_singleton, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        PiMeasureBox.zero_mem_box _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [PiMeasureBox.box_measure_singleton, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem exists_independent_box_family {σ τ : Type} [Fintype σ] [Fintype τ] {Z : SampleDomain → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → SampleDomain → ℤ, (∀ β, Loc (W β)) ∧ (pairConsistencyIndicator.map (fun ω β => W β ω) = Measure.pi fun β => uniformExpIntervalMeasure
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z pairConsistencyIndicator := by
  classical
  haveI : Nonempty (∀ β, PiMeasureBox.box (w β)) := ⟨fun β => ⟨0, PiMeasureBox.zero_mem_box _⟩⟩
  obtain ⟨E, hE, hi⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (∀ β, PiMeasureBox.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), map_box_values_eq_pi hE,
    indepFun_of_indep (hi.mono (AuxiliaryTheory.PrimeCoordinates.Locality.determined_comp E fun e β => (e β : ℤ))
      (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Z))⟩
theorem exists_renaming_coupling {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : SampleDomain → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : finiteRenamingGroup, pairConsistencyIndicator.real {ω | rename2 g f ω ≠ f' ω} ≤ totalVariationDistance (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map f') := by
  obtain ⟨I, hI, hI'⟩ := AuxiliaryTheory.PrimeCoordinates.Locality.exists_common_dependence h h'
  obtain ⟨g, -, hg⟩ := AuxiliaryTheory.PrimeCoordinates.exists_renaming_mismatch_le hI hI' fun A => by
    have := abs_sub_le_total_variation (pairConsistencyIndicator.map f) (pairConsistencyIndicator.map f') A
    rw [map_measureReal_apply (measurable_of_local h) .of_discrete,
      map_measureReal_apply (measurable_of_local h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace GrowthScale
variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_scale_atTop : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.hIndexJ.mono_left R.hU
theorem tendsto_ultralimit_of_bounded {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.ultralimitFiltration f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem ultralimit_eq_of_tendsto {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.ultralimitFiltration f = x :=
  h.limUnder_eq
private theorem tendsto_div_scale_and_budget_bounds {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) ∧ 0 ≤ R.budget z ∧ R.budget z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.tendsto_scale_atTop.eventually_gt_atTop 0] with i a b hIndexJ
    exact ⟨div_nonneg a hIndexJ.le, (div_le_iff₀ hIndexJ).2 b⟩
  have hT := R.tendsto_ultralimit_of_bounded (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem AdmissibleLogWidth.nonneg2 {z} (h : R.AdmissibleLogWidth z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem AdmissibleLogWidth.tendsto_pairing {z} (h : R.AdmissibleLogWidth z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.budget z)) :=
  (R.tendsto_div_scale_and_budget_bounds h.nonneg2 h.2.choose_spec.2).1
theorem AdmissibleLogWidth.budget_mem_Ico {z} (h : R.AdmissibleLogWidth z) : 0 ≤ R.budget z ∧ R.budget z < 2 :=
  have := R.tendsto_div_scale_and_budget_bounds h.nonneg2 h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem admissible_of_tendsto_div_scale {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logSquaredScale i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.AdmissibleLogWidth z ∧ R.budget z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.ultralimit_eq_of_tendsto h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.tendsto_scale_atTop.eventually_gt_atTop 0] with i a hIndexJ
  exact ((div_lt_iff₀ hIndexJ).1 a).le
private theorem ExpBounded.exists_nonneg_exponential_bound {u : IntegerSequence} (h : R.ExpBounded u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.tendsto_scale_atTop.eventually_ge_atTop 0] with i a hIndexJ
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hIndexJ))
theorem ExpBounded.tendsto_log_div {u : ℕ → ℕ} (h : R.ExpBounded (constantLift u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (u i))) ∧ 0 ≤ R.budget fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := ExpBounded.exists_nonneg_exponential_bound h
  have := R.tendsto_div_scale_and_budget_bounds (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.tendsto_scale_atTop.eventually_ge_atTop 0] with i hi hIndexJ
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC hIndexJ]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [constantLift] using hi
theorem ExpBounded.add {u v : IntegerSequence} (h : R.ExpBounded u) (h' : R.ExpBounded v) : R.ExpBounded (u + v) := by
  obtain ⟨C, hC, hu⟩ := ExpBounded.exists_nonneg_exponential_bound h
  obtain ⟨C', hC', hWitness⟩ := ExpBounded.exists_nonneg_exponential_bound h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, hWitness, R.tendsto_scale_atTop.eventually_ge_atTop 1] with i a b hIndexJ
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem ExpBounded.mul {u v : IntegerSequence} (h : R.ExpBounded u) (h' : R.ExpBounded v) : R.ExpBounded (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', hWitness⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, hWitness] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem ExpBounded.neg2 {u : IntegerSequence} (h : R.ExpBounded u) : R.ExpBounded (-u) := by
  simpa [GrowthScale.ExpBounded] using h
theorem exponential_bound_const (c : ℤ) : R.ExpBounded fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.tendsto_scale_atTop.eventually_ge_atTop 1] with i hIndexJ
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem zero_is_small : R.IsInverseScaleError fun _ => 0 :=
  isBigO_zero _ _
theorem IsInverseScaleError.add {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ) (h' : R.IsInverseScaleError δ') : R.IsInverseScaleError fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem IsInverseScaleError.const_mul2 {δ : ℕ → ℝ} (h : R.IsInverseScaleError δ) (c : ℝ) : R.IsInverseScaleError fun i => c * δ i :=
  h.const_mul_left c
theorem IsInverseScaleError.sum2 {δ : σ → ℕ → ℝ} (h : ∀ α, R.IsInverseScaleError (δ α)) : R.IsInverseScaleError fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem IsInverseScaleError.mono' {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.IsInverseScaleError δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem IsInverseScaleError.mono {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.IsInverseScaleError δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem IsInverseScaleError.congr' {δ δ' : ℕ → ℝ} (h : R.IsInverseScaleError δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.IsInverseScaleError δ' :=
  IsBigO.congr' h e .rfl

theorem ApproxEqualProcesses.refl2 (Z : IntegerProcess) : R.ApproxEqualProcesses Z Z := by
  unfold GrowthScale.ApproxEqualProcesses
  simpa using R.zero_is_small
theorem ApproxEqualProcesses.symm {Z Z'} (h : R.ApproxEqualProcesses Z Z') : R.ApproxEqualProcesses Z' Z :=
  IsInverseScaleError.congr' h (.of_forall fun i => congrArg pairConsistencyIndicator.real (Set.ext fun _ => ne_comm))
theorem ApproxEqualProcesses.comp {Z Z' : σ → IntegerProcess} (h : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.ApproxEqualProcesses (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (IsInverseScaleError.sum2 (δ := fun α i => pairConsistencyIndicator.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (disagreement_family_le_sum (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem ApproxEqualJointLaws.symm {Z Z' : σ → IntegerProcess} (h : R.ApproxEqualJointLaws Z Z') : R.ApproxEqualJointLaws Z' Z :=
  IsInverseScaleError.congr' h (.of_forall fun i => total_variation_symm _ _)
theorem close_laws_of_small_disagreement {Z Z' : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) : R.ApproxEqualJointLaws Z Z' :=
  (IsInverseScaleError.sum2 h).mono (fun i => total_variation_nonneg _ _) fun i =>
    (total_variation_le_disagreement (AuxiliaryTheory.PrimeCoordinates.Loc.stack (l · i)) (AuxiliaryTheory.PrimeCoordinates.Loc.stack (l' · i))).trans
        (disagreement_family_le_sum _ _)
theorem close_laws_renaming {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties2) : R.ApproxEqualJointLaws
    (fun α => g • Z α) Z := by
  refine zero_is_small.congr' (.of_forall fun i => ?_)
  have e : (pairConsistencyIndicator.map fun ω α => (g • Z α) i ω) = pairConsistencyIndicator.map fun ω α => Z α i ω := by
    conv_rhs => rw [← map_renaming_eq_self (g i)⁻¹]
    rw [Measure.map_map (measurable_local_family (l · i)) (measurable_renaming _)]
    rfl
  simp only [e, total_variation_self]

theorem JointBoxLaw.of_close_laws {Z Z' : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ApproxEqualJointLaws Z Z') : R.JointBoxLaw Z' z :=
  ⟨l', h.2.1, (IsInverseScaleError.add hl.symm h.2.2).mono (fun i => total_variation_nonneg _ _) fun i => total_variation_triangle _ _ _⟩
theorem JointBoxLaw.close_laws {Z Z' : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    (h' : R.JointBoxLaw Z' z) : R.ApproxEqualJointLaws Z Z' :=
  (IsInverseScaleError.add h.2.2 h'.2.2).mono (fun i => total_variation_nonneg _ _) fun i =>
    (total_variation_triangle _ (Measure.pi fun α => uniformExpIntervalMeasure (z α i)) _).trans (by rw [total_variation_symm (Measure.pi _)])
theorem JointBoxLaw.smul {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (g : ProjectiveVarieties2) : R.JointBoxLaw
    (fun α => g • Z α) z :=
  h.of_close_laws (fun α i => (h.1 α i).rename2 (g i)) (close_laws_renaming h.1 g).symm
theorem JointBoxLaw.map_total_variation_is_small {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => uniformExpIntervalMeasure
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => total_variation_nonneg _ _) fun i => by
    have e : pairConsistencyIndicator.map (fun ω => F i fun α => Z α i ω) = (pairConsistencyIndicator.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurable_local_family (h.1 · i))).symm
    rw [e]
    exact total_variation_map_le _ _ _
theorem JointBoxLaw.comp {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (e : τ ↪ σ) : R.JointBoxLaw (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => total_variation_nonneg _ _) fun i => by
    have := total_variation_map_le (pairConsistencyIndicator.map fun ω α => Z α i ω) (Measure.pi fun α => uniformExpIntervalMeasure (z α i)) fun x b => x
        (e b)
    rwa [PiMeasureBox.map_pi_comp_embedding, Measure.map_map .of_discrete (measurable_local_family
        (h.1 · i))] at this⟩
theorem JointBoxLaw.coordinate2 {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (α : σ) : R.BoxLaw (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem BoxLaw.box_total_variation_is_small {Z z} (h : R.BoxLaw Z z) : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure
    (z i)) :=
  h.2.2.mono (fun i => total_variation_nonneg _ _) fun i => by
    have := total_variation_map_le (pairConsistencyIndicator.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => uniformExpIntervalMeasure
        (z i)) fun x => x ()
    rwa [PiMeasureBox.map_pi_unit_eval, Measure.map_map .of_discrete (measurable_local_family
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem box_law_of_small_total_variation {Z : IntegerProcess} {z} (l : ∀ i, Loc (Z i)) (hz : R.AdmissibleLogWidth z)
    (h : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i))) : R.BoxLaw Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => total_variation_nonneg _ _) fun i => by
    have := total_variation_map_le (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (measurable_of_local (l i)), PiMeasureBox.map_const_unit_pi] at this⟩
theorem BoxLaw.le_ack_five_factorial_add {Z z} (h : R.BoxLaw Z z) : R.ImportedBelow Z fun i => Real.exp (z i) :=
  h.box_total_variation_is_small.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (abs_sub_le_total_variation (pairConsistencyIndicator.map (Z i)) (uniformExpIntervalMeasure (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (measurable_of_local (h.1 () i)) .of_discrete, measureReal_def (uniformExpIntervalMeasure _),
      PiMeasureBox.box_measure_outside_zero, ENNReal.toReal_zero, sub_zero] at this

theorem JointBoxLaw.approx_indep_of_other_coords {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ApproxIndependent (Z α) (Z ∘ e) :=
  (((h.map_total_variation_is_small fun _ x => (x α, fun b => x (e b))).add (h.map_total_variation_is_small fun _ x => x α)).add
    (h.map_total_variation_is_small fun _ x b => x (e b))).mono (fun i => total_variation_nonneg _ _) fun i => by
    simp only [PiMeasureBox.map_pi_eval_prod_eq _ α e he]
    exact (total_variation_triangle _ (((Measure.pi fun α => uniformExpIntervalMeasure (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => uniformExpIntervalMeasure (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((total_variation_prod_le _ _ _ _).trans_eq (congrArg₂ (· + ·) (total_variation_symm _ _) (total_variation_symm _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem ApproxIndependent.comp {Z : IntegerProcess} {V : σ → IntegerProcess} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.ApproxIndependent Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ApproxIndependent Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => total_variation_nonneg _ _) fun i => by
    have hVMeasurable := measurable_local_family (l' · i)
    have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, fun α => V α i ω))
      ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((measurable_of_local (l i)).prodMk hVMeasurable),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete hVMeasurable] at this
theorem approx_indep_of_indepFun {Z : IntegerProcess} {V : σ → IntegerProcess} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) pairConsistencyIndicator) : R.ApproxIndependent Z V :=
  zero_is_small.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_of_local (l i)).aemeasurable
      (measurable_local_family (l' · i)).aemeasurable).1 (h i), total_variation_self])
theorem JointBoxLaw.option {V : σ → IntegerProcess} {v} (h : R.JointBoxLaw V v) {Z z} (hDataZ : R.BoxLaw Z z)
    (hi : R.ApproxIndependent Z V) :
    R.JointBoxLaw (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (hDataZ.1 ()) h.1, fun o => o.rec (hDataZ.2.1 ()) h.2.1,
    ((IsInverseScaleError.add hi hDataZ.box_total_variation_is_small).add h.2.2).mono (fun i => total_variation_nonneg _ _) fun i => by
    have mp := (measurable_of_local (hDataZ.1 () i)).prodMk (measurable_local_family (h.1 · i))
    have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, fun α => V α i ω))
      ((uniformExpIntervalMeasure (z i)).prod (Measure.pi fun α => uniformExpIntervalMeasure (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [PiMeasureBox.map_option_elim_pi, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((total_variation_triangle _ ((pairConsistencyIndicator.map (Z i)).prod
      (pairConsistencyIndicator.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (total_variation_prod_le _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem exists_renaming_of_close_laws {Z Z' : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.ApproxEqualJointLaws Z Z') : ∃ g : ProjectiveVarieties2, ∀ α, R.ApproxEqualProcesses (g • Z α) (Z' α) := by
  choose g hg using fun i => exists_renaming_coupling (AuxiliaryTheory.PrimeCoordinates.Loc.stack (h · i)) (AuxiliaryTheory.PrimeCoordinates.Loc.stack
      (h' · i))
  exact ⟨g, fun α => IsInverseScaleError.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem exists_exact_independent_boxes {Z : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.AdmissibleLogWidth (w β)) :
    ∃ W : τ → IntegerProcess, R.JointBoxLaw W w ∧ (∀ i, pairConsistencyIndicator.map (fun ω β => W β i ω) = Measure.pi fun β => uniformExpIntervalMeasure
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) pairConsistencyIndicator := by
  choose W hl hm hi using fun i => exists_independent_box_family (AuxiliaryTheory.PrimeCoordinates.Loc.stack (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, zero_is_small.congr' (.of_forall fun i => by
    simp only [hm i, total_variation_self])⟩, hm, hi⟩
theorem remove_basic_tensor {Z : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.AdmissibleLogWidth w) :
    ∃ W : IntegerProcess, R.BoxLaw W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) pairConsistencyIndicator := by
  obtain ⟨W, hW, -, hi⟩ := exists_exact_independent_boxes (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem exists_independent_box_extension {Z : σ → IntegerProcess} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.AdmissibleLogWidth
    (w β)) :
    ∃ W : τ → IntegerProcess, R.JointBoxLaw W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) pairConsistencyIndicator) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.JointBoxLaw (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.JointBoxLaw (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := exists_exact_independent_boxes h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => total_variation_nonneg _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have hFMeasurable : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (measurable_local_family (h · i))
  have hWMeasurable := measurable_local_family (hW.1 · i)
  have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => uniformExpIntervalMeasure (y γ i)).prod (Measure.pi fun β => uniformExpIntervalMeasure
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [PiMeasureBox.map_sum_elim_pi, Measure.map_map .of_discrete (hFMeasurable.prodMk hWMeasurable),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hFMeasurable.aemeasurable hWMeasurable.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((total_variation_prod_le _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def coordinateStabilizer (I : Finset CoordSlot) : Subgroup finiteRenamingGroup where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem DisjointCoordinateStabilizers.exists_subgroup {ι : Type} {H : ι → Set ProjectiveVarieties2} (h : DisjointCoordinateStabilizers H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties2, (K : Set ProjectiveVarieties2) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (coordinateStabilizer (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, coordinateStabilizer]; exact Iff.rfl⟩
end GrowthScale

end AuxiliaryTheory.GrowthScaleModels
